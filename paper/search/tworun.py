"""Two-run self-similar cycles of reverse-and-add, decided by automata.

Base B, w = B - 1, T(x) = x + rev(x). A two-run number is a top string, a
run of digit u, a center, a run of w - u and a bottom string, with u = 0
or w, the runs facing each other. A self-similar cycle of period P is a
family x(n) whose P rows all have this form, with T^P(x(n)) = x(n + d).
The runs keep a differing mirror pair, so every member is a Lychrel
number.

The decomposition into outer strings and a center, which meet only
through the carries the runs pass on, is the one the public repository
dew-web/lychrel-self-similar describes (docs/METHOD.md at af89ef4). This code is written from that
description and the column algebra below; none of that repository's
code was read or run.

Columns. Column j of a D-digit number x pairs digit j with digit
D - 1 - j; an odd D leaves a middle digit. With s the column's digit
sum, the low digit's carry runs inward (from column j - 1) and the high
digit's carry runs outward (from column j + 1). If y = T(x) has one
more digit (an overflow), y's column j pairs x's low output at column j
with x's high output at column j - 1 (the new top digit is 1). A run
column pairs u with w - u, so s = w: it passes both carries and writes
w or 0 on each side. y keeps facing runs exactly when the carry cin
entering the low run and the carry cout leaving the center through the
high run differ.

Outer automaton. Read x^0's columns from the outside in; carry, for
each phase t, the low carry a, the carry r that the column's high digit
must send outward, and p, the previous column's high output (which the
next phase needs after an overflow). Every phase's column follows from
x^0's, so x^P's column can be compared with x^0's: they are equal on
the outer strings. A state hands over to the runs when every phase has
a + r = 1 and, after an overflow, p = w * a; then cin_t = a_t.

Center automaton. From the runs inward, x^P's runs are d columns longer
than x^0's, so x^P's column j equals x^0's column j - d: the state
keeps the last d columns of x^0, starting with d run columns. A center
closes at the middle: each phase t reaches it at its own column, since
D_t = D_0 + (overflows before t); the closing runs d + 1 layers.
"""
# Standard Library
import argparse
import collections
import json
import sys
import time


def necklaces(period):
    """Overflow patterns: an even, nonzero count, one per rotation."""
    out = []
    for m in range(1 << period):
        bits = tuple((m >> (period - 1 - i)) & 1 for i in range(period))
        if sum(bits) == 0 or sum(bits) % 2:
            continue
        if bits == min(bits[i:] + bits[:i] for i in range(period)):
            out.append(bits)
    return out


def full_column(base, a, r, lo, hi):
    """One phase's full column: (low output, carry out, high output, b)."""
    s = lo + hi
    out = []
    for b in (0, 1):
        if (s + b) // base == r:
            out.append(((s + a) % base, (s + a) // base, (s + b) % base, b))
    return out


def advance(base, ov, state, col):
    """Every successor of one column of x^0, as (state, x^P's column).

    state is a flat tuple (a, r, p) per phase; p is kept only after an
    overflow (0 otherwise), since only then does the next phase read it.
    """
    period = len(ov)
    out = []

    def rec(t, lo, hi, acc):
        if t == period:
            out.append((tuple(acc), (lo, hi)))
            return
        a, r, p = state[3 * t:3 * t + 3]
        for lo_out, a2, hi_out, b in full_column(base, a, r, lo, hi):
            nxt = p if ov[t] else hi_out
            rec(t + 1, lo_out, nxt, acc + [a2, b, hi_out if ov[t] else 0])

    rec(0, col[0], col[1], [])
    return out


def initial_state(ov):
    """Before column 0: no carry in, r = the overflow, p = the new 1."""
    return tuple(v for o in ov for v in (0, o, 1 if o else 0))


def hand_over(base, ov, state):
    """The carry signal cin if state hands over to the runs, else None."""
    w = base - 1
    cin = []
    for t, o in enumerate(ov):
        a, r, p = state[3 * t:3 * t + 3]
        if a + r != 1 or (o and p != w * a):
            return None
        cin.append(a)
    return tuple(cin)


def run_state(base, ov, cin):
    """The state inside the runs for a carry signal (a fixed point)."""
    w = base - 1
    return tuple(v for o, c in zip(ov, cin)
                 for v in (c, 1 - c, w * c if o else 0))


def run_column(base, cin):
    """x^0's run column (u_0, w - u_0), from the last phase's carry."""
    w = base - 1
    u0 = w * (1 - cin[-1])
    return (u0, w - u0)


def outer(base, ov, limit=None):
    """Explore the outer automaton completely (or to a state limit).

    Returns (signals, nstates, complete, parents): signals maps each
    carry signal to one handing-over state; parents maps each state to
    (parent state, column) for reconstruction, with None at column 0.
    """
    parents = {}
    queue = collections.deque()
    init = initial_state(ov)
    for col in ((lo, hi) for lo in range(base) for hi in range(1, base)):
        for ns, xp in advance(base, ov, init, col):
            if xp == col and ns not in parents:
                parents[ns] = (None, col)
                queue.append(ns)
    signals = {}
    complete = True
    while queue:
        state = queue.popleft()
        cin = hand_over(base, ov, state)
        if cin is not None and cin not in signals:
            signals[cin] = state
        for col in ((lo, hi) for lo in range(base) for hi in range(base)):
            for ns, xp in advance(base, ov, state, col):
                if xp == col and ns not in parents:
                    if limit is not None and len(parents) >= limit:
                        complete = False
                        continue
                    parents[ns] = (state, col)
                    queue.append(ns)
    return signals, len(parents), complete, parents


def phase_kind(layer, half):
    """A phase's work at a closing layer: 'full', 'mid', 'close', None."""
    if layer < half // 2:
        return 'full'
    if layer == half // 2:
        return 'mid' if half % 2 else 'close'
    return None


def closes(base, ov, state, buf, odd, middle):
    """Whether the center closes here: D_0 = 2 M_0 + odd, x^0's middle
    digit `middle` (odd only), with x^0's full columns already read.

    Layer i is column M_0 + i. Phase t has e + o_t half-columns past M_0
    (o_t overflows before it). x^P's full columns at layers 0 .. d - 1
    must equal buf (x^0's last d columns) and its middle x^0's middle.
    """
    period = len(ov)
    d = sum(ov) // 2
    o = [sum(ov[:t]) for t in range(period + 1)]
    halves = [odd + o[t] for t in range(period + 1)]

    def layer(i, st, prev_p):
        # prev_p: each phase's high output at the previous layer.
        if i > d:
            return True
        return phase(i, 0, st, prev_p, list(prev_p), list(st), None, None)

    def phase(i, t, st, prev_p, new_p, new_st, lo_part, hi_part):
        if t == period:
            return check_xp(i, lo_part, hi_part) and layer(
                i + 1, tuple(new_st), tuple(new_p))
        kind = phase_kind(i, halves[t])
        a, r = st[3 * t], st[3 * t + 1]
        if t == 0:
            lo, hi = (middle, None) if kind == 'mid' else (None, None)
        else:
            lo, hi = lo_part, hi_part
        if kind is None or kind == 'close':
            if kind == 'close' and a != r:
                return False
            return phase(i, t + 1, st, prev_p, new_p, new_st, None,
                         prev_p[t] if ov[t] and kind == 'close' else None)
        if kind == 'mid':
            digit = lo if (t == 0 or not ov[t - 1]) else hi
            v = 2 * digit + a
            if v // base != r:
                return False
            return phase(i, t + 1, st, prev_p, new_p, new_st, v % base,
                         prev_p[t] if ov[t] else None)
        for lo_out, a2, hi_out, b in full_column(base, a, r, lo, hi):
            st2 = list(new_st)
            st2[3 * t], st2[3 * t + 1] = a2, b
            p2 = list(new_p)
            p2[t] = hi_out
            nxt = prev_p[t] if ov[t] else hi_out
            if phase(i, t + 1, st, prev_p, p2, st2, lo_out, nxt):
                return True
        return False

    def check_xp(i, lo_part, hi_part):
        kind = phase_kind(i, halves[period])
        if kind == 'full':
            return (lo_part, hi_part) == buf[i]
        if kind == 'mid':
            digit = lo_part if not ov[period - 1] else hi_part
            return digit == middle
        return True

    prev_p = tuple(state[3 * t + 2] for t in range(period))
    return layer(0, state, prev_p)


def center(base, ov, cin, limit=None, want_parents=False, levels=None):
    """Explore the center automaton for one carry signal.

    Returns (found, nstates, complete, parents): found is None or
    (node, odd, middle) for a closing center. If levels is a list, the
    number of new states at each depth is appended to it.
    """
    d = sum(ov) // 2
    start = (run_state(base, ov, cin), (run_column(base, cin), ) * d)
    parents = {start: None}
    frontier = [start]
    complete = True
    while frontier:
        if levels is not None:
            levels.append(len(frontier))
        nxt = []
        for node in frontier:
            state, buf = node
            for odd in (0, 1):
                for middle in (range(base) if odd else (None, )):
                    if closes(base, ov, state, buf, odd, middle):
                        return ((node, odd, middle), len(parents), True,
                                parents)
            for col in ((lo, hi) for lo in range(base) for hi in range(base)):
                for ns, xp in advance(base, ov, state, col):
                    if xp != buf[0]:
                        continue
                    child = (ns, buf[1:] + (col, ))
                    if child in parents:
                        continue
                    if limit is not None and len(parents) >= limit:
                        complete = False
                        continue
                    parents[child] = (node, col) if want_parents else node
                    nxt.append(child)
        frontier = nxt
    return None, len(parents), complete, parents


def member(base, ov, digits, switch):
    """Whether the automata accept one known family member x^0.

    digits: x^0, top first, with long facing runs; switch: a column
    inside the runs with at least d run columns before it, where the
    outer automaton hands over and the center automaton starts. Returns
    the carry signal of an accepting path, or None.
    """
    d = sum(ov) // 2
    nd = len(digits)
    low, high = digits[::-1], digits
    cols = [(low[j], high[j]) for j in range(nd // 2)]
    middle = low[nd // 2] if nd % 2 else None
    states = set()
    for ns, xp in advance(base, ov, initial_state(ov), cols[0]):
        if xp == cols[0] and cols[0][1] >= 1:
            states.add(ns)
    for col in cols[1:switch]:
        states = {
            ns
            for st in states
            for ns, xp in advance(base, ov, st, col) if xp == col
        }
    for st in states:
        cin = hand_over(base, ov, st)
        if cin is None:
            continue
        nodes = {(st, (run_column(base, cin), ) * d)}
        for col in cols[switch:]:
            nodes = {(ns, buf[1:] + (col, ))
                     for state, buf in nodes
                     for ns, xp in advance(base, ov, state, col)
                     if xp == buf[0]}
        for state, buf in nodes:
            if closes(base, ov, state, buf, nd % 2, middle):
                return cin
    return None


def path(parents, node):
    """x^0's columns from the start of an automaton to node."""
    cols = []
    while parents.get(node) is not None:
        node, col = parents[node]
        cols.append(col)
    return cols[::-1]


def build(base, outer_cols, cin, center_cols, odd, middle, n):
    """x^0's digits, top first, with n run columns between the parts."""
    cols = outer_cols + [run_column(base, cin)] * n + center_cols
    low = [c[0] for c in cols]
    high = [c[1] for c in cols]
    mid = [middle] if odd else []
    return high + mid + low[::-1]


def value(digits, base):
    out = 0
    for g in digits:
        out = out * base + g
    return out


def digits_of(x, base):
    out = []
    while x:
        x, g = divmod(x, base)
        out.append(g)
    return out[::-1] or [0]


def tee(x, base):
    """One reverse-and-add step on an integer."""
    return x + value(digits_of(x, base)[::-1], base)


def verify(base, ov, digits_fn, ns):
    """Direct check: T^P(x(n)) = x(n + d), no palindrome on the way."""
    period, d = len(ov), sum(ov) // 2
    for n in ns:
        x = value(digits_fn(n), base)
        for _ in range(period):
            g = digits_of(x, base)
            if g == g[::-1]:
                return False
            x = tee(x, base)
        if x != value(digits_fn(n + d), base):
            return False
    return True


def decide(base, ov, olimit=None, climit=None, rebuild=True):
    """Outer and center decisions for one overflow pattern."""
    t0 = time.time()
    signals, nouter, ocomplete, oparents = outer(base, ov, olimit)
    rows = []
    for cin, hstate in sorted(signals.items()):
        found, ncenter, ccomplete, cparents = center(base,
                                                     ov,
                                                     cin,
                                                     climit,
                                                     want_parents=rebuild)
        row = dict(cin=''.join(map(str, cin)),
                   center_states=ncenter,
                   center_complete=ccomplete,
                   found=found is not None)
        if found is not None and rebuild:
            node, odd, middle = found
            ocols = path(oparents, hstate)
            ccols = path(cparents, node)
            row.update(odd=odd,
                       middle=middle,
                       outer_len=len(ocols),
                       center_len=len(ccols))
            mk = (lambda n, o=ocols, c=ccols, s=cin, e=odd, m=middle: build(
                base, o, s, c, e, m, n))
            nmin = max(1, sum(ov) // 2) + 1
            row['verified'] = verify(base, ov, mk, range(nmin, nmin + 3))
            row['x0'] = ''.join('%d,' % g for g in mk(nmin)).rstrip(',')
            row['n'] = nmin
        rows.append(row)
    return dict(base=base,
                ov=''.join(map(str, ov)),
                outer_states=nouter,
                outer_complete=ocomplete,
                signals=rows,
                seconds=round(time.time() - t0, 3))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-b', '--base', type=int, required=True)
    parser.add_argument('-p', '--period', type=int, required=True)
    parser.add_argument('-o',
                        '--overflow',
                        default=None,
                        help='one overflow pattern, e.g. 100100; default:'
                        ' every pattern up to rotation')
    parser.add_argument('-l', '--outer-limit', type=int, default=None)
    parser.add_argument('-c', '--center-limit', type=int, default=None)
    parser.add_argument('-j',
                        '--json',
                        default=None,
                        help='write one JSON record per pattern here')
    args = parser.parse_args(argv)
    if args.overflow:
        pats = [tuple(int(ch) for ch in args.overflow)]
        if len(pats[0]) != args.period:
            parser.error('the pattern length must equal the period')
    else:
        pats = necklaces(args.period)
    out = open(args.json, 'w') if args.json else None
    nfound = 0
    for ov in pats:
        rec = decide(args.base, ov, args.outer_limit, args.center_limit)
        nfound += sum(r['found'] for r in rec['signals'])
        line = json.dumps(rec, sort_keys=True)
        print(line)
        if out:
            out.write(line + '\n')
    if out:
        out.close()
    print('patterns %d, centers found %d' % (len(pats), nfound))
    return 0


if __name__ == '__main__':
    sys.exit(main())
