#!/usr/bin/env python3
"""Generate print-ready 300-DPI body figures for lychrel-base-6-families.

Produces:
  - discovery_architecture.png (two-column wide schematic, 6.70 x 3.25 in)
  - carry_columns.png          (single-column 1:1 print scale, 3.28 x 1.72 in)
  - seed_counts.png            (single-column 1:1 print scale, 3.28 x 2.05 in)
"""

# Standard Library
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle

OUTDIR = Path(__file__).resolve().parent

CENTER = (
    '5120533331114012031402333345503345444504511114303'
    '0303402105410435042415533433154131110322133335011'
)


def complement(word):
    return ''.join(str(5 - int(digit)) for digit in word)


def base6(n):
    if n == 0:
        return '0'
    digits = []
    while n:
        n, digit = divmod(n, 6)
        digits.append(str(digit))
    return ''.join(reversed(digits))


def reverse_add(word):
    return base6(int(word, 6) + int(word[::-1], 6))


def block_sum(first, second, carry):
    width = len(first)
    outgoing, remainder = divmod(int(first, 6) + int(second, 6) + carry, 6 ** width)
    return base6(remainder).zfill(width), outgoing


@dataclass(frozen=True)
class Form:
    left: str
    high: str
    center: str
    low: str
    right: str

    def word(self, m):
        return self.left + self.high * m + self.center + self.low * m + self.right

    def step(self):
        right, a = block_sum(self.right, self.left[::-1], 0)
        center, b = block_sum(self.center, self.center[::-1], a)
        left, c = block_sum(self.left, self.right[::-1], b)
        high, low = str(5 * (1 - b)), str(5 * (1 - a))
        if c:
            left, center, right = '1' + left, high + center, low + right
        return Form(left, high, center, low, right), (a, b, c)


X = Form('133535', '5', CENTER, '0', '003443')
Y = Form('13343', '0', complement(CENTER), '5', '52443')


def certificate(start):
    form = start
    forms, carries = [form], []
    for _ in range(12):
        form, row = form.step()
        forms.append(form)
        carries.append(row)
    return forms, carries

INK = '#1A1A1A'
DARK = '#163A54'
NAVY = '#1B4F72'
MUTED = '#4A5568'
RULE = '#C5D2DB'
CRIMSON = '#8B2635'
TEAL = '#1E7A74'
GOLD = '#C98A1A'
FAINT_CRIMSON = '#F7E7E9'
FAINT_TEAL = '#E2F1EF'
FAINT_BLUE = '#EDF3F8'
FAINT_GOLD = '#FDF5E6'
DIGITS = ['#EEF1F4', '#D7DFE6', '#B9C7D2', '#90A5B5', '#647F93', '#3A556A']

plt.rcParams.update({'font.family': 'DejaVu Sans', 'pdf.fonttype': 42})


def draw_discovery_architecture():
    """Two-column schematic: 12-step evolution of x(9) -> x(12) plus 3-stage proof flow."""
    fig, ax = plt.subplots(figsize=(6.70, 2.95), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01)
    ax.set(xlim=(0, 480), ylim=(212, 0))
    ax.set_axis_off()

    forms, _ = certificate(X)
    m = 9
    pixel = 2.86
    center_x = 240.0

    ax.text(6, 10, '12-Step Self-Similar Evolution x(9) \u2192 x(12) and Discovery-to-Kernel Architecture',
            fontsize=9.2, fontweight='bold', color=DARK, va='center')
    ax.text(10, 24, 'Step t', fontsize=8.0, color=MUTED, va='center')
    ax.text(center_x, 24, 'Base-6 digits (most significant at left; centered on midpoint)',
            fontsize=8.0, color=MUTED, ha='center', va='center')
    ax.text(472, 24, 'Digits', fontsize=8.0, color=MUTED, ha='right', va='center')

    word = X.word(m)
    for t in range(13):
        form = X if t == 12 else forms[t]
        run = m + 3 if t == 12 else m - t // 2
        assert form.word(run) == word
        left = center_x - len(word) * pixel / 2.0
        y = 35 + t * 7.2
        x_run = range(len(form.left), len(form.left) + run)
        z_run = range(len(word) - len(form.right) - run, len(word) - len(form.right))
        for i, digit in enumerate(word):
            in_run = i in x_run or i in z_run
            fill = (CRIMSON if digit == '5' else TEAL) if in_run else DIGITS[int(digit)]
            ax.add_patch(Rectangle((left + pixel * i, y - 2.8), pixel, 5.6, lw=0, fc=fill))
        weight = 'bold' if t in (0, 12) else 'normal'
        ax.text(28, y, str(t), fontsize=7.6, ha='right', va='center', weight=weight, color=INK)
        ax.text(472, y, str(len(word)), fontsize=7.6, ha='right', va='center', weight=weight, color=INK)
        word = reverse_add(word)

    # Legend strip
    ly = 134
    ax.text(10, ly, 'Fixed digits:', fontsize=7.6, color=MUTED, va='center')
    for j, fill in enumerate(DIGITS):
        ax.add_patch(Rectangle((72 + j * 13, ly - 3.2), 13, 6.4, lw=0, fc=fill))
    ax.text(72, ly + 7.5, '0', fontsize=7.0, color=MUTED, ha='left', va='center')
    ax.text(150, ly + 7.5, '5', fontsize=7.0, color=MUTED, ha='right', va='center')
    ax.add_patch(Rectangle((174, ly - 3.2), 13, 6.4, lw=0, fc=CRIMSON))
    ax.text(192, ly, 'Run of 5s (m \u2192 m+3)', fontsize=7.6, color=INK, va='center')
    ax.add_patch(Rectangle((312, ly - 3.2), 13, 6.4, lw=0, fc=TEAL))
    ax.text(330, ly, 'Run of 0s (m \u2192 m+3)', fontsize=7.6, color=INK, va='center')

    ax.plot([6, 474], [148, 148], color=RULE, lw=0.7)

    # Three-box discovery & proof architecture strip (generous width and margin)
    boxes = [
        (6, 145, FAINT_GOLD, GOLD, '1. EXTERNAL C SEARCH',
         'Cert Only: 399 necklaces (P \u2264 12)',
         '287.7M BFS states \u2192 49 pairs',
         'Yields 98-digit center M'),
        (167, 145, FAINT_TEAL, TEAL, '2. COMPLEMENT DUALITY',
         'Lean Kernel: d \u21a6 5\u2212d, c \u21a6 1\u2212c',
         r'Maps $x(m)$ center $M \leftrightarrow y(m)\,\overline{M}$',
         'Base-B automaton iso. \u03c6'),
        (328, 145, FAINT_BLUE, NAVY, '3. LEAN 4 PURE KERNEL',
         '155 audited decls, 0 sorry, std axioms',
         'Lemma S (m \u2265 6) + direct (m \u2264 5)',
         '6 orbits, 12(D\u2212110); 1079 open'),
    ]
    for bx, bw, fc, ec, head, l1, l2, l3 in boxes:
        ax.add_patch(FancyBboxPatch(
            (bx, 154), bw, 53, boxstyle='round,pad=1.5,rounding_size=3.5',
            facecolor=fc, edgecolor=ec, linewidth=0.9,
        ))
        ax.text(bx + 5, 164, head, fontsize=7.2, fontweight='bold', color=ec, va='center')
        ax.text(bx + 5, 176, l1, fontsize=7.0, color=INK, va='center')
        ax.text(bx + 5, 187, l2, fontsize=7.0, color=INK, va='center')
        ax.text(bx + 5, 198, l3, fontsize=7.0, color=MUTED, va='center')

    for ax_x in (154, 315):
        ax.annotate('', xy=(ax_x + 11, 180), xytext=(ax_x, 180),
                    arrowprops={'arrowstyle': '->', 'color': MUTED, 'lw': 1.1})

    fig.savefig(OUTDIR / 'discovery_architecture.png', dpi=300, facecolor='white')
    plt.close(fig)


def draw_carry_columns():
    """Single-column 1:1 print-scale diagram of 155540003_6 + 300045551_6 = 500025554_6."""
    fig, ax = plt.subplots(figsize=(3.28, 1.72), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0, right=1, top=1, bottom=0)
    ax.set(xlim=(0, 236), ylim=(124, 0))
    ax.set_axis_off()

    s = '155540003'
    result = reverse_add(s)
    assert result == '500025554'

    xs = [76 + i * 18.5 for i in range(9)]
    for a, b, color in [(1, 3, FAINT_CRIMSON), (5, 7, FAINT_TEAL)]:
        ax.add_patch(Rectangle((xs[a] - 8.5, 22), xs[b] - xs[a] + 17, 74, lw=0, fc=color))

    ax.text(xs[2], 12, 'upper 5-run', fontsize=8.0, color=CRIMSON, ha='center', va='center', weight='bold')
    ax.text(xs[4], 12, 'mid', fontsize=8.0, color=MUTED, ha='center', va='center')
    ax.text(xs[6], 12, 'lower 0-run', fontsize=8.0, color=TEAL, ha='center', va='center', weight='bold')

    incoming = [''] * len(s)
    carry = 0
    for i in reversed(range(len(s))):
        incoming[i] = str(carry)
        carry = (int(s[i]) + int(s[::-1][i]) + carry) // 6
    assert carry == 0 and ''.join(incoming) == '111100000'

    rows = [
        (33, 'carry in', incoming, 8.2, MUTED, 'normal'),
        (50, 'word', s, 10.5, INK, 'normal'),
        (67, '+ rev', s[::-1], 10.5, INK, 'normal'),
        (86, 'sum', result, 10.5, DARK, 'bold'),
    ]
    for y, title, row, size, col, wt in rows:
        ax.text(63, y, title, fontsize=8.0, color=MUTED, ha='right', va='center')
        for x, d in zip(xs, row):
            ax.text(x, y, d, fontsize=size, color=col, ha='center', va='center',
                    family='DejaVu Sans Mono', weight=wt)

    ax.plot([xs[0] - 7, xs[-1] + 7], [76, 76], color=INK, lw=0.8)
    ax.annotate('', xy=(xs[0], 105), xytext=(xs[-1], 105),
                arrowprops={'arrowstyle': '->', 'color': MUTED, 'lw': 0.9})
    ax.text(118, 116, 'Right-to-left (base 6): 5 + 0 + c \u2192 carry c',
            fontsize=8.0, color=MUTED, ha='center', va='center')

    fig.savefig(OUTDIR / 'carry_columns.png', dpi=300, facecolor='white')
    plt.close(fig)


def draw_seed_counts():
    """Single-column 1:1 print-scale occupancy matrix for the six seeds across D = 108..116."""
    fig, ax = plt.subplots(figsize=(3.28, 2.02), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0, right=1, top=1, bottom=0)
    ax.set(xlim=(0, 248), ylim=(146, 0))
    ax.set_axis_off()

    seeds = [(f, m, f.word(m)) for f in (Y, X) for m in range(3)]
    seeds.sort(key=lambda row: (len(row[2]), 0 if row[0] == Y else 1))
    dims = list(range(108, 117))
    xs = [70 + 20.5 * i for i in range(len(dims))]

    ax.text(4, 10, 'Two iterates per seed at each occupied length',
            fontsize=8.3, fontweight='bold', color=DARK, va='center')
    ax.text(4, 26, 'Seed', fontsize=8.0, color=MUTED, va='center')
    for x, d in zip(xs, dims):
        ax.text(x, 26, str(d), fontsize=8.0, color=MUTED, ha='center', va='center')

    cumulative = Counter()
    for i, (f, m, seed) in enumerate(seeds):
        word = seed
        counts = Counter()
        while len(word) <= dims[-1]:
            counts[len(word)] += 1
            word = reverse_add(word)
        y = 43 + 13.5 * i
        family = 'x' if f == X else 'y'
        ax.text(4, y, f'{family}({m})', fontsize=8.2, color=INK, va='center', weight='bold')
        for x, d in zip(xs, dims):
            if counts[d]:
                assert counts[d] == 2
                ax.scatter(
                    [x - 3.2, x + 3.2], [y, y], s=18,
                    marker='o' if f == X else 's',
                    facecolor=CRIMSON if f == X else TEAL, linewidth=0,
                )
            else:
                ax.add_patch(Rectangle((x - 6, y - 0.4), 12, 0.8, lw=0, fc=RULE))
            cumulative[d] += sum(v for length, v in counts.items() if length <= d)

    ax.plot([4, xs[-1] + 9], [122, 122], color=RULE, lw=0.7)
    ax.text(4, 134, 'Cumulative', fontsize=7.6, color=DARK, fontweight='bold', va='center')
    for x, d in zip(xs, dims):
        ax.text(x, 134, str(cumulative[d]), fontsize=8.0, color=DARK,
                fontweight='bold' if d >= 113 else 'normal', ha='center', va='center')

    fig.savefig(OUTDIR / 'seed_counts.png', dpi=300, facecolor='white')
    plt.close(fig)


if __name__ == '__main__':
    draw_discovery_architecture()
    draw_carry_columns()
    draw_seed_counts()
    log = (
        'discovery_architecture.png generated (6.70x2.95 in, 300 DPI): x(9)->x(12) + 3-stage flow.\n'
        'carry_columns.png generated (3.28x1.72 in, 300 DPI): 155540003_6 + 300045551_6 = 500025554_6.\n'
        'seed_counts.png generated (3.28x2.02 in, 300 DPI): 6-seed occupancy through 116 digits.\n'
    )
    (OUTDIR / 'make_figures.out').write_text(log, encoding='utf-8')
    print(log.strip())
