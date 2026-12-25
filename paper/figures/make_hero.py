#!/usr/bin/env python3
"""Generate 1:1 print-scale 300-DPI panoramic Page-1 Hero Graphic for lychrel-base-6-families.

Designed directly at placed print dimensions (6.30 in x 1.56 in, 4.04:1 aspect ratio;
placed at width=0.93\\linewidth = 6.30 in -> exact 1.00x font scale!) so every label,
tick, legend entry, and annotation renders at >= 8.0 pt in the final PDF.
"""

# Standard Library
from dataclasses import dataclass
import json
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from matplotlib.patches import Rectangle
import numpy as np

OUTDIR = Path(__file__).resolve().parent
DRAFT6 = OUTDIR.parent

CENTER = (
    '5120533331114012031402333345503345444504511114303'
    '0303402105410435042415533433154131110322133335011'
)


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


def certificate(start):
    form = start
    forms, carries = [form], []
    for _ in range(12):
        form, row = form.step()
        forms.append(form)
        carries.append(row)
    return forms, carries

NAVY = '#1B4F72'
DARK = '#163A54'
CRIMSON = '#8B2635'
TEAL = '#1E7A74'
GOLD = '#C98A1A'
RULE = '#B8C7D1'
MUTED = '#4A5568'
INK = '#1A1A1A'
DIGITS = ['#EAECEF', '#D5DCE2', '#B7C4CE', '#8FA2B0', '#647C8E', '#3A5366']

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8.0,
    'text.color': INK,
    'axes.labelcolor': INK,
    'xtick.color': MUTED,
    'ytick.color': MUTED,
    'mathtext.fontset': 'stix',
    'axes.spines.top': False,
    'axes.spines.right': False,
})


def main():
    forms_x, _ = certificate(X)

    # Exact 1:1 print dimensions: 0.93 * 6.78 in = 6.30 in wide x 1.50 in tall (4.20:1)
    fig = plt.figure(figsize=(6.30, 1.50), dpi=300, facecolor='white')
    outer = GridSpec(
        1, 3, figure=fig,
        width_ratios=[1.25, 1.05, 1.00],
        left=0.045, right=0.988, top=0.82, bottom=0.25, wspace=0.33,
    )

    # ------------------------------------------------------------------
    # Panel (a): 12-Step Self-Similar Digit Carpet x(6) -> x(9)
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(outer[0])
    m = 6
    word = X.word(m)
    max_len = len(X.word(m + 3))
    assert len(word) == 122 and max_len == 128

    for t in range(13):
        form = X if t == 12 else forms_x[t]
        run = m + 3 if t == 12 else m - t // 2
        assert form.word(run) == word
        x_start = (max_len - len(word)) / 2.0
        left_run = range(len(form.left), len(form.left) + run)
        right_run = range(len(word) - len(form.right) - run, len(word) - len(form.right))
        for i, ch in enumerate(word):
            in_run = i in left_run or i in right_run
            fill = (CRIMSON if ch == '5' else TEAL) if in_run else DIGITS[int(ch)]
            ax_a.add_patch(Rectangle((x_start + i, t - 0.44), 1.0, 0.88, lw=0, fc=fill))
        word = reverse_add(word)

    ax_a.set(xlim=(-1, max_len + 1), ylim=(12.7, -0.7))
    ax_a.set_yticks([0, 6, 12])
    ax_a.set_yticklabels(['0', '6', '12'], fontsize=8.0)
    ax_a.set_xticks([])
    ax_a.set_ylabel('Step $t$', fontsize=8.0, labelpad=1.5)
    ax_a.spines[:].set_visible(False)
    ax_a.tick_params(axis='y', length=0, pad=2)
    ax_a.set_title('(a) 12-Step Carry Carpet', fontsize=8.3, fontweight='bold', color=DARK, pad=4)

    # Clean color-keyed caption directly below Panel (a) without covering digits
    ax_a.text(0.02, -0.15, r'$x(6)\!\to\!x(9)$:', transform=ax_a.transAxes,
              fontsize=8.0, color=INK, ha='left', va='top')
    ax_a.text(0.49, -0.15, r'$\blacksquare\,5^m$', transform=ax_a.transAxes,
              fontsize=8.0, color=CRIMSON, ha='left', va='top')
    ax_a.text(0.76, -0.15, r'$\blacksquare\,0^m$', transform=ax_a.transAxes,
              fontsize=8.0, color=TEAL, ha='left', va='top')

    # ------------------------------------------------------------------
    # Panel (b): BFS Center-Search Frontier Across 49 Mirror Pairs
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(outer[1])
    rec = json.loads((DRAFT6 / 'search-record.json').read_text(encoding='utf-8'))
    levels = [int(v) for v in rec['levels'].split(',')]
    assert len(levels) == 50 and rec['states'] == 287670768
    depths = np.arange(len(levels))
    levels_m = np.array(levels) / 1e6

    ax_b.grid(axis='y', color=RULE, alpha=0.5, lw=0.5)
    ax_b.set_axisbelow(True)
    ax_b.fill_between(depths, 0, levels_m, color='#DCE9F1', alpha=0.85, zorder=2)
    ax_b.plot(depths, levels_m, color=NAVY, lw=1.3, zorder=3)
    ax_b.plot(49, levels_m[-1], 'o', ms=4.2, color=CRIMSON, zorder=4)
    ax_b.annotate(
        '49 pairs', xy=(49.0, levels_m[-1] + 1.0), xytext=(46.0, 22.8), ha='right',
        fontsize=8.0, color=CRIMSON, fontweight='bold',
        arrowprops={'arrowstyle': '->', 'color': CRIMSON, 'lw': 0.85, 'connectionstyle': 'arc3,rad=-0.42'},
    )
    ax_b.set(
        xlim=(0, 56), ylim=(0, 26.0),
        xticks=[0, 15, 30, 49], yticks=[0, 10, 20],
    )
    ax_b.set_xlabel('Mirror depth $d$', fontsize=8.0, labelpad=1.5)
    ax_b.set_ylabel('States (M)', fontsize=8.0, labelpad=1.5)
    ax_b.spines[['left', 'bottom']].set_color(RULE)
    ax_b.tick_params(length=2, labelsize=8.0, pad=1.5)
    ax_b.set_title('(b) BFS Frontier (287.7M)', fontsize=8.3, fontweight='bold', color=DARK, pad=4)

    # ------------------------------------------------------------------
    # Panel (c): Six Disjoint Trajectories Count Below 6^D
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(outer[2])
    seed_lens = [110, 112, 114, 108, 110, 112]
    ds = np.arange(107, 126)
    counts = np.array([sum(2 * max(0, int(d) + 1 - L) for L in seed_lens) for d in ds])
    assert counts[ds == 113][0] == 36 and counts[ds == 125][0] == 180

    ax_c.grid(axis='y', color=RULE, alpha=0.5, lw=0.5)
    ax_c.set_axisbelow(True)
    ax_c.axvline(113, ls=':', color=GOLD, lw=1.0, zorder=1)
    ax_c.step(ds, counts, where='post', color=TEAL, lw=1.4, zorder=3)
    ax_c.scatter([108, 113, 120, 125], [2, 36, 120, 180], s=14, color=NAVY, zorder=4)
    ax_c.text(113.6, 148, r'$12(D{-}110)$', fontsize=8.0, color=DARK, fontweight='bold')
    ax_c.text(113.5, 16, r'$D \geq 113$', fontsize=8.0, color=GOLD, fontweight='bold')
    ax_c.set(
        xlim=(107, 125.8), ylim=(-5, 198),
        xticks=[108, 113, 119, 125], yticks=[0, 60, 120, 180],
    )
    ax_c.set_xlabel('Base-6 digits $D$', fontsize=8.0, labelpad=1.5)
    ax_c.set_ylabel(r'Count $< 6^D$', fontsize=8.0, labelpad=1.5)
    ax_c.spines[['left', 'bottom']].set_color(RULE)
    ax_c.tick_params(length=2, labelsize=8.0, pad=1.5)
    ax_c.set_title('(c) Six-Orbit Count', fontsize=8.3, fontweight='bold', color=DARK, pad=4)

    out_png = OUTDIR / 'hero_lychrel_base6.png'
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)

    out_log = OUTDIR / 'hero_lychrel_base6.out'
    out_log.write_text(
        f'hero_lychrel_base6.png generated (6.30x1.50 in = 1:1 print scale, 4.20:1, 300 DPI)\n'
        f'Panel (a): x(6) (122 digits) -> x(9) (128 digits), 13 rows verified against integer revAdd6\n'
        f'Panel (b): BFS frontier depths 0..49, peak {max(levels)} at depth {levels.index(max(levels))}, total {rec["states"]}\n'
        f'Panel (c): six-seed count D=107..125, D=113 -> 36, D=125 -> 180 (exact 12(D-110))\n',
        encoding='utf-8',
    )
    print(out_log.read_text(encoding='utf-8').strip())


if __name__ == '__main__':
    main()
