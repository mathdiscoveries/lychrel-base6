/* tworun_c.c: the outer and center automata of tworun.py, compiled.
 *
 * Same semantics as tworun.py (its docstring gives the column algebra):
 * a state is, for each phase t, the low carry a, the required outward
 * carry r and (after an overflow) the previous column's high output p;
 * the center state adds the last d columns of x^0. tworun.py is the
 * reference; test_tworun.py compares the two on small cases.
 *
 * Usage:
 *   tworun_c -m outer  -b B -o OV [-l LIMIT] [-t SECONDS] [-c CIN -r]
 *   tworun_c -m center -b B -o OV -c CIN [-l LIMIT] [-t SECONDS] [-r]
 *   -h prints this help.
 * outer prints the states, completeness and every carry signal that
 * hands over to the runs; with -c CIN -r it prints the outer columns of
 * one state handing over with CIN. center prints the states,
 * completeness, and whether a center closes; with -r, the center's
 * columns and its closing. Columns print as low:high, outside in.
 * -t stops the search after SECONDS of wall-clock time; a stopped search
 * prints complete=0 stopped=1 with what it reached (states, levels).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXP 24
#define MAXD 12

typedef struct {
    uint64_t lo, hi;
} skey;

typedef struct {
    int a[MAXP], r[MAXP], p[MAXP];
    int buf[MAXD][2];
} state_t;

static int B, P, DL, CENTER;
static int ov[MAXP], cin[MAXP];
static int pbits, cbits;

static skey *order;      /* states in insertion order */
static uint64_t *table;  /* index + 1 into order, 0 when empty */
static uint64_t *parent; /* parent index, with -r */
static uint64_t cap, mask, nstates, limit;
static int complete = 1, want_parent, stopped;
static double tlimit; /* -t, seconds of wall-clock time; 0 for none */
static struct timespec t_start;

/* Checked once every 1024 expansions: past -t, the search stops and
 * is reported incomplete. */
static int out_of_time(uint64_t i) {
    if (tlimit <= 0 || (i & 1023))
        return 0;
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    double used = (double)(now.tv_sec - t_start.tv_sec) +
                  (double)(now.tv_nsec - t_start.tv_nsec) / 1e9;
    if (used < tlimit)
        return 0;
    stopped = 1;
    complete = 0;
    return 1;
}

static int bits_for(int n) {
    int b = 0;
    while ((1 << b) < n)
        b++;
    return b;
}

static void put(skey *k, int *pos, uint64_t v, int w) {
    for (int i = 0; i < w; i++, (*pos)++) {
        uint64_t bit = (v >> i) & 1;
        if (*pos < 64)
            k->lo |= bit << *pos;
        else
            k->hi |= bit << (*pos - 64);
    }
}

static uint64_t get(const skey *k, int *pos, int w) {
    uint64_t v = 0;
    for (int i = 0; i < w; i++, (*pos)++) {
        uint64_t bit =
            *pos < 64 ? (k->lo >> *pos) & 1 : (k->hi >> (*pos - 64)) & 1;
        v |= bit << i;
    }
    return v;
}

static skey pack(const state_t *s) {
    skey k = {0, 0};
    int pos = 0;
    for (int t = 0; t < P; t++) {
        put(&k, &pos, s->a[t], 1);
        put(&k, &pos, s->r[t], 1);
        if (ov[t])
            put(&k, &pos, s->p[t], pbits);
    }
    if (CENTER)
        for (int i = 0; i < DL; i++)
            put(&k, &pos, s->buf[i][0] * B + s->buf[i][1], cbits);
    k.hi |= (uint64_t)1 << 63; /* occupied flag; never a state bit */
    return k;
}

static void unpack(const skey *k, state_t *s) {
    int pos = 0;
    memset(s, 0, sizeof(*s));
    for (int t = 0; t < P; t++) {
        s->a[t] = get(k, &pos, 1);
        s->r[t] = get(k, &pos, 1);
        if (ov[t])
            s->p[t] = get(k, &pos, pbits);
    }
    if (CENTER)
        for (int i = 0; i < DL; i++) {
            int c = get(k, &pos, cbits);
            s->buf[i][0] = c / B;
            s->buf[i][1] = c % B;
        }
}

static uint64_t mix(skey k) {
    uint64_t z = k.lo * 0x9E3779B97F4A7C15ULL ^ k.hi;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

/* Index of k, inserting it (with parent) if new; UINT64_MAX when the
 * limit stops an insertion. *isnew is set when inserted. */
static uint64_t insert(skey k, uint64_t par, int *isnew) {
    uint64_t h = mix(k) & mask;
    *isnew = 0;
    while (table[h]) {
        skey o = order[table[h] - 1];
        if (o.lo == k.lo && o.hi == k.hi)
            return table[h] - 1;
        h = (h + 1) & mask;
    }
    if (nstates >= limit) {
        complete = 0;
        return UINT64_MAX;
    }
    order[nstates] = k;
    if (want_parent)
        parent[nstates] = par;
    table[h] = ++nstates;
    *isnew = 1;
    return nstates - 1;
}

static int lookup(skey k, uint64_t *idx) {
    uint64_t h = mix(k) & mask;
    while (table[h]) {
        skey o = order[table[h] - 1];
        if (o.lo == k.lo && o.hi == k.hi) {
            *idx = table[h] - 1;
            return 1;
        }
        h = (h + 1) & mask;
    }
    return 0;
}

/* ---- one column of x^0 through every phase ---- */

static state_t cur, nxt;
static int in_l, in_h;
static uint64_t cur_idx;
static void (*on_child)(const state_t *);

static void rec(int t, int lo, int hi) {
    if (t == P) {
        if (!CENTER) {
            if (lo != in_l || hi != in_h)
                return;
        } else {
            if (lo != cur.buf[0][0] || hi != cur.buf[0][1])
                return;
            for (int i = 0; i + 1 < DL; i++) {
                nxt.buf[i][0] = cur.buf[i + 1][0];
                nxt.buf[i][1] = cur.buf[i + 1][1];
            }
            nxt.buf[DL - 1][0] = in_l;
            nxt.buf[DL - 1][1] = in_h;
        }
        on_child(&nxt);
        return;
    }
    int s = lo + hi;
    int lo_out = (s + cur.a[t]) % B, a2 = (s + cur.a[t]) / B;
    for (int b = 0; b < 2; b++) {
        if ((s + b) / B != cur.r[t])
            continue;
        int hi_out = (s + b) % B;
        nxt.a[t] = a2;
        nxt.r[t] = b;
        nxt.p[t] = ov[t] ? hi_out : 0;
        rec(t + 1, lo_out, ov[t] ? cur.p[t] : hi_out);
    }
}

static void expand(const state_t *s, int l, int h) {
    cur = *s;
    memset(&nxt, 0, sizeof(nxt));
    in_l = l;
    in_h = h;
    rec(0, l, h);
}

static void add_child(const state_t *c) {
    int isnew;
    insert(pack(c), cur_idx, &isnew);
}

/* ---- closing at the middle (center only) ---- */

static int halves[MAXP + 1], cl_odd, cl_mid;

static int kind_of(int i, int half) {
    /* 0 none, 1 full, 2 mid, 3 close */
    if (i < half / 2)
        return 1;
    if (i == half / 2)
        return half % 2 ? 2 : 3;
    return 0;
}

static int cl_layer(int i, const int *a, const int *r, const int *pp);

static int cl_phase(int i, int t, const int *a, const int *r, const int *pp,
                    int *na, int *nr, int *np, int lo_part, int hi_part) {
    if (t == P) {
        int k = kind_of(i, halves[P]);
        if (k == 1 && (lo_part != cur.buf[i][0] || hi_part != cur.buf[i][1]))
            return 0;
        if (k == 2 && (ov[P - 1] ? hi_part : lo_part) != cl_mid)
            return 0;
        return cl_layer(i + 1, na, nr, np);
    }
    int k = kind_of(i, halves[t]);
    int lo = lo_part, hi = hi_part;
    if (t == 0) {
        lo = k == 2 ? cl_mid : -1;
        hi = -1;
    }
    if (k == 0 || k == 3) {
        if (k == 3 && a[t] != r[t])
            return 0;
        return cl_phase(i, t + 1, a, r, pp, na, nr, np, -1,
                        (ov[t] && k == 3) ? pp[t] : -1);
    }
    if (k == 2) {
        int digit = (t == 0 || !ov[t - 1]) ? lo : hi;
        int v = 2 * digit + a[t];
        if (v / B != r[t])
            return 0;
        return cl_phase(i, t + 1, a, r, pp, na, nr, np, v % B,
                        ov[t] ? pp[t] : -1);
    }
    int s = lo + hi;
    int lo_out = (s + a[t]) % B, a2 = (s + a[t]) / B;
    for (int b = 0; b < 2; b++) {
        if ((s + b) / B != r[t])
            continue;
        int hi_out = (s + b) % B;
        int sa = na[t], sr = nr[t], sp = np[t];
        na[t] = a2;
        nr[t] = b;
        np[t] = hi_out;
        int ok = cl_phase(i, t + 1, a, r, pp, na, nr, np, lo_out,
                          ov[t] ? pp[t] : hi_out);
        na[t] = sa;
        nr[t] = sr;
        np[t] = sp;
        if (ok)
            return 1;
    }
    return 0;
}

static int cl_layer(int i, const int *a, const int *r, const int *pp) {
    if (i > DL)
        return 1;
    int na[MAXP], nr[MAXP], np[MAXP];
    memcpy(na, a, sizeof(int) * P);
    memcpy(nr, r, sizeof(int) * P);
    memcpy(np, pp, sizeof(int) * P);
    return cl_phase(i, 0, a, r, pp, na, nr, np, -1, -1);
}

static int closes(const state_t *s, int odd, int middle) {
    int o = 0;
    for (int t = 0; t <= P; t++) {
        halves[t] = odd + o;
        if (t < P)
            o += ov[t];
    }
    cl_odd = odd;
    cl_mid = middle;
    cur = *s;
    return cl_layer(0, s->a, s->r, s->p);
}

/* ---- reconstruction ---- */

static skey want;
static int matched;

static void match_child(const state_t *c) {
    skey k = pack(c);
    if (k.lo == want.lo && k.hi == want.hi)
        matched = 1;
}

static void print_path(uint64_t idx, int first_from_init,
                       const state_t *init) {
    /* Walk parents back to the root; print columns root to idx. */
    uint64_t chain[1 << 16];
    int n = 0;
    while (1) {
        chain[n++] = idx;
        if (parent[idx] == UINT64_MAX)
            break;
        idx = parent[idx];
        if (n >= (1 << 16)) {
            printf("path too long\n");
            return;
        }
    }
    printf("columns");
    for (int j = n - 1; j >= 0; j--) {
        state_t from;
        if (j == n - 1) {
            if (!first_from_init)
                continue; /* the center's root is the start state */
            from = *init;
        } else {
            unpack(&order[chain[j + 1]], &from);
        }
        want = order[chain[j]];
        matched = 0;
        on_child = match_child;
        for (int l = 0; l < B && !matched; l++)
            for (int h = 0; h < B && !matched; h++) {
                expand(&from, l, h);
                if (matched)
                    printf(" %d:%d", l, h);
            }
    }
    printf("\n");
}

static void usage(void) {
    puts("tworun_c -m outer|center -b BASE -o OVERFLOW [-c SIGNAL] "
         "[-l LIMIT] [-t SECONDS] [-r]");
    puts("  -m  mode: outer (end strings) or center");
    puts("  -b  base");
    puts("  -o  overflow pattern, e.g. 010101010101");
    puts("  -c  carry signal (center; outer with -r)");
    puts("  -l  state limit (default 16777216)");
    puts("  -t  wall-clock limit in seconds (default 0: none); a stopped "
         "search prints complete=0 stopped=1");
    puts("  -r  reconstruct: print the columns of a solution");
    puts("  -h  this help");
}

int main(int argc, char **argv) {
    const char *mode = NULL, *ovs = NULL, *cins = NULL;
    limit = 1u << 24;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-h")) {
            usage();
            return 0;
        } else if (!strcmp(argv[i], "-r"))
            want_parent = 1;
        else if (i + 1 < argc && !strcmp(argv[i], "-m"))
            mode = argv[++i];
        else if (i + 1 < argc && !strcmp(argv[i], "-b"))
            B = atoi(argv[++i]);
        else if (i + 1 < argc && !strcmp(argv[i], "-o"))
            ovs = argv[++i];
        else if (i + 1 < argc && !strcmp(argv[i], "-c"))
            cins = argv[++i];
        else if (i + 1 < argc && !strcmp(argv[i], "-l"))
            limit = strtoull(argv[++i], NULL, 10);
        else if (i + 1 < argc && !strcmp(argv[i], "-t"))
            tlimit = atof(argv[++i]);
        else {
            usage();
            return 2;
        }
    }
    if (!mode || !ovs || B < 2) {
        usage();
        return 2;
    }
    clock_gettime(CLOCK_MONOTONIC, &t_start);
    CENTER = !strcmp(mode, "center");
    P = (int)strlen(ovs);
    if (P < 1 || P > MAXP)
        return 2;
    int nov = 0;
    for (int t = 0; t < P; t++) {
        ov[t] = ovs[t] - '0';
        nov += ov[t];
    }
    DL = nov / 2;
    if (cins) {
        if ((int)strlen(cins) != P)
            return 2;
        for (int t = 0; t < P; t++)
            cin[t] = cins[t] - '0';
    }
    if (CENTER && (!cins || DL < 1 || DL > MAXD || nov % 2))
        return 2;
    pbits = bits_for(B);
    cbits = bits_for(B * B);
    int total = 2 * P + nov * pbits + (CENTER ? DL * cbits : 0);
    if (total > 127) {
        printf("error: %d state bits exceed 127\n", total);
        return 2;
    }
    cap = 1;
    while (cap < limit + limit / 2 + 16)
        cap <<= 1;
    mask = cap - 1;
    order = malloc(sizeof(skey) * (limit + 1));
    table = calloc(cap, sizeof(uint64_t));
    if (want_parent)
        parent = malloc(sizeof(uint64_t) * (limit + 1));
    if (!order || !table || (want_parent && !parent)) {
        printf("error: out of memory\n");
        return 3;
    }
    int w = B - 1;
    on_child = add_child;
    if (!CENTER) {
        state_t init;
        memset(&init, 0, sizeof(init));
        for (int t = 0; t < P; t++) {
            init.r[t] = ov[t];
            init.p[t] = ov[t] ? 1 : 0;
        }
        cur_idx = UINT64_MAX;
        for (int l = 0; l < B; l++)
            for (int h = 1; h < B; h++)
                expand(&init, l, h);
        /* signals seen: a bitmask per state that hands over */
        static unsigned char seen[1 << MAXP];
        long nsig = 0;
        uint64_t hit = UINT64_MAX;
        for (uint64_t i = 0; i < nstates; i++) {
            if (out_of_time(i))
                break;
            state_t s;
            unpack(&order[i], &s);
            int ok = 1;
            unsigned m = 0;
            for (int t = 0; t < P && ok; t++) {
                if (s.a[t] + s.r[t] != 1 || (ov[t] && s.p[t] != w * s.a[t]))
                    ok = 0;
                m |= (unsigned)s.a[t] << t;
            }
            if (ok && !seen[m]) {
                seen[m] = 1;
                nsig++;
            }
            if (ok && cins && hit == UINT64_MAX) {
                int same = 1;
                for (int t = 0; t < P; t++)
                    same &= s.a[t] == cin[t];
                if (same)
                    hit = i;
            }
            cur_idx = i;
            for (int l = 0; l < B; l++)
                for (int h = 0; h < B; h++)
                    expand(&s, l, h);
        }
        printf("mode=outer base=%d ov=%s states=%llu complete=%d "
               "stopped=%d signals=%ld",
               B, ovs, (unsigned long long)nstates, complete, stopped, nsig);
        for (unsigned m = 0; m < (1u << P); m++)
            if (seen[m]) {
                printf(" ");
                for (int t = 0; t < P; t++)
                    printf("%d", (m >> t) & 1);
            }
        printf("\n");
        if (want_parent && cins) {
            if (hit == UINT64_MAX)
                printf("columns none\n");
            else
                print_path(hit, 1, &init);
        }
        return 0;
    }
    state_t start;
    memset(&start, 0, sizeof(start));
    for (int t = 0; t < P; t++) {
        start.a[t] = cin[t];
        start.r[t] = 1 - cin[t];
        start.p[t] = ov[t] ? w * cin[t] : 0;
    }
    int u0 = w * (1 - cin[P - 1]);
    for (int i = 0; i < DL; i++) {
        start.buf[i][0] = u0;
        start.buf[i][1] = w - u0;
    }
    int isnew;
    insert(pack(&start), UINT64_MAX, &isnew);
    uint64_t found = UINT64_MAX;
    int f_odd = -1, f_mid = -1;
    uint64_t level_end = nstates, levels[4096];
    int nlevels = 0;
    for (uint64_t i = 0; i < nstates && found == UINT64_MAX; i++) {
        if (out_of_time(i))
            break;
        if (i == level_end) {
            if (nlevels < 4096)
                levels[nlevels++] = nstates - level_end;
            level_end = nstates;
        }
        state_t s;
        unpack(&order[i], &s);
        for (int odd = 0; odd < 2 && found == UINT64_MAX; odd++)
            for (int m = 0; m < (odd ? B : 1); m++)
                if (closes(&s, odd, odd ? m : -1)) {
                    found = i;
                    f_odd = odd;
                    f_mid = odd ? m : -1;
                    break;
                }
        if (found != UINT64_MAX)
            break;
        cur_idx = i;
        on_child = add_child;
        for (int l = 0; l < B; l++)
            for (int h = 0; h < B; h++)
                expand(&s, l, h);
    }
    printf("mode=center base=%d ov=%s cin=%s states=%llu complete=%d "
           "stopped=%d found=%d",
           B, ovs, cins, (unsigned long long)nstates,
           found != UINT64_MAX ? 1 : complete, stopped, found != UINT64_MAX);
    if (found != UINT64_MAX)
        printf(" odd=%d middle=%d", f_odd, f_mid);
    printf(" levels=1");
    for (int j = 0; j < nlevels; j++)
        printf(",%llu", (unsigned long long)levels[j]);
    printf("\n");
    if (want_parent && found != UINT64_MAX)
        print_path(found, 0, &start);
    return 0;
}
