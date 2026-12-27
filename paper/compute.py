#!/usr/bin/env python3
"""Hermetic exact arithmetic and archive verifier for lychrel-base-6-families.

Runs with Python standard library plus `ouropen_emit` only, with zero read
access to any manuscript or metadata file. Computes from first principles:
  1. Both 12-step symbolic carry certificates for x(m) and y(m) and their
     center complement duality.
  2. Exact base-10 decimal expansions of x(0) and y(0) (86 and 84 digits).
  3. Direct integer reverse-and-add checks for m = 0..120 in both families
     and six-seed trajectory disjointness and exact counts for D = 107..150.
  4. Hand arithmetic checks (14_6 + 41_6, 155540003_6, 1079 = 4555_6, 196).
  5. Exact verification of the archived C search summary inputs
     `search-record.json` and `sweep.tar.gz` (Proposition 10).
"""

from __future__ import annotations

# Standard Library
import gzip
from itertools import product
import json
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter

OUTDIR = Path(__file__).resolve().parent

CENTER = (
    '5120533331114012031402333345503345444504511114303'
    '0303402105410435042415533433154131110322133335011'
)


def complement(word: str) -> str:
    return ''.join(str(5 - int(digit)) for digit in word)


def base6(n: int) -> str:
    if n == 0:
        return '0'
    digits = []
    while n:
        n, digit = divmod(n, 6)
        digits.append(str(digit))
    return ''.join(reversed(digits))


def reverse_add(word: str) -> str:
    return base6(int(word, 6) + int(word[::-1], 6))


def block_sum(first: str, second: str, carry: int) -> tuple[str, int]:
    """Add equal-width base-6 words and preserve leading zeros."""
    assert len(first) == len(second)
    width = len(first)
    total = int(first, 6) + int(second, 6) + carry
    outgoing, remainder = divmod(total, 6 ** width)
    return base6(remainder).zfill(width), outgoing


class Form:
    __slots__ = ('left', 'high', 'center', 'low', 'right')

    def __init__(self, left: str, high: str, center: str, low: str, right: str) -> None:
        self.left = left
        self.high = high
        self.center = center
        self.low = low
        self.right = right

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Form):
            return NotImplemented
        return (self.left, self.high, self.center, self.low, self.right) == (
            other.left, other.high, other.center, other.low, other.right,
        )

    def word(self, m: int) -> str:
        assert m >= 0
        return self.left + self.high * m + self.center + self.low * m + self.right

    def step(self) -> tuple['Form', tuple[int, int, int]]:
        assert self.left[0] != '0' and len(self.left) == len(self.right)
        assert int(self.low) + int(self.high) == 5
        right, a = block_sum(self.right, self.left[::-1], 0)
        center, b = block_sum(self.center, self.center[::-1], a)
        left, c = block_sum(self.left, self.right[::-1], b)
        high, low = str(5 * (1 - b)), str(5 * (1 - a))
        if c:
            left, center, right = '1' + left, high + center, low + right
        return Form(left, high, center, low, right), (a, b, c)

    def regrouped(self) -> 'Form':
        return Form(
            self.left + self.high * 6,
            self.high,
            self.high * 3 + self.center + self.low * 3,
            self.low,
            self.low * 6 + self.right,
        )


X = Form('133535', '5', CENTER, '0', '003443')
Y = Form('13343', '0', complement(CENTER), '5', '52443')


def certificate(start: Form) -> tuple[list[Form], list[tuple[int, int, int]]]:
    form = start
    forms, carries = [form], []
    for _ in range(12):
        form, row = form.step()
        forms.append(form)
        carries.append(row)
    assert forms[-1] == start.regrouped()
    assert all(a + b == 1 for a, b, _ in carries)
    assert [c for _, _, c in carries] == [0, 1] * 6
    return forms, carries


def schedule_count(period: int) -> int:
    necklaces = set()
    for bits in product('01', repeat=period):
        if bits.count('1') == 0 or bits.count('1') % 2:
            continue
        necklaces.add(min(bits[i:] + bits[:i] for i in range(period)))
    return len(necklaces)


def iter_tar_gz_members(path: Path):
    """Read regular files from a POSIX ustar `.tar.gz` using only `gzip`."""
    raw = gzip.decompress(path.read_bytes())
    pos = 0
    end = len(raw)
    while pos + 512 <= end:
        hdr = raw[pos:pos + 512]
        pos += 512
        if hdr == b'\x00' * 512:
            break
        name = hdr[0:100].split(b'\x00', 1)[0].decode('utf-8')
        prefix = hdr[345:500].split(b'\x00', 1)[0].decode('utf-8')
        if prefix:
            name = f'{prefix}/{name}'
        size_str = hdr[124:136].split(b'\x00', 1)[0].strip()
        size = int(size_str, 8) if size_str else 0
        typeflag = hdr[156:157]
        data = raw[pos:pos + size]
        pos += ((size + 511) // 512) * 512
        if typeflag in (b'0', b'\x00', b''):
            yield name, data


def box1_python_witness() -> bool:
    """Execute the Section 1 nine-line Python witness box verbatim."""
    M = ('5120533331114012031402333345503345444504511114303'
         '0303402105410435042415533433154131110322133335011')
    def b6(n):
        return str(n) if n < 6 else b6(n // 6) + str(n % 6)
    seed = word = '133535' + M + '003443'
    for _ in range(12):
        assert word != word[::-1]
        word = b6(int(word, 6) + int(word[::-1], 6))
    assert word == '133535' + '555' + M + '000' + '003443'
    return seed == X.word(0) and word == X.word(3)


def main() -> None:
    e = Emitter()
    e.check('box1_python_verbatim', box1_python_witness())

    # 1. Exact decimal expansions of x(0) and y(0)
    x0_dec = int(X.word(0), 6)
    y0_dec = int(Y.word(0), 6)
    x0_str = str(x0_dec)
    y0_str = str(y0_dec)
    e.check('center_len_98', len(CENTER) == 98, f'len={len(CENTER)}')
    e.check('x0_dec_digits_86', len(x0_str) == 86, f'len={len(x0_str)}')
    e.check('y0_dec_digits_84', len(y0_str) == 84, f'len={len(y0_str)}')
    e.emit('x0_dec_digits', len(x0_str), note='Base-10 digit length of x(0)')
    e.emit('y0_dec_digits', len(y0_str), note='Base-10 digit length of y(0)')
    e.emit('x0_dec_hi', x0_str[:43], tex=x0_str[:43], note='Upper 43 decimal digits of x(0)')
    e.emit('x0_dec_lo', x0_str[43:], tex=x0_str[43:], note='Lower 43 decimal digits of x(0)')
    e.emit('y0_dec_hi', y0_str[:42], tex=y0_str[:42], note='Upper 42 decimal digits of y(0)')
    e.emit('y0_dec_lo', y0_str[42:], tex=y0_str[42:], note='Lower 42 decimal digits of y(0)')

    # 2. Both 12-step symbolic carry certificates and duality
    forms_x, carries_x = certificate(X)
    forms_y, carries_y = certificate(Y)
    e.check(
        'step1_outer_blocks',
        (forms_x[1].left, forms_x[1].right) == ('522240', '543214')
        and (forms_y[1].left, forms_y[1].right) == ('52212', '31214'),
    )
    e.check(
        'carry_signals',
        carries_x == [(0, 1, 0), (1, 0, 1)] * 6
        and carries_y == [(1, 0, 0), (0, 1, 1)] * 6,
    )
    e.check(
        'center_duality',
        all(complement(xf.center) == yf.center for xf, yf in zip(forms_x, forms_y)),
    )
    e.emit('x_step1_A', forms_x[1].left, tex=forms_x[1].left, note='Step-1 outer left block of x(m)')
    e.emit('x_step1_Z', forms_x[1].right, tex=forms_x[1].right, note='Step-1 outer right block of x(m)')
    e.emit('y_step1_A', forms_y[1].left, tex=forms_y[1].left, note='Step-1 outer left block of y(m)')
    e.emit('y_step1_Z', forms_y[1].right, tex=forms_y[1].right, note='Step-1 outer right block of y(m)')

    # 3. Direct integer reverse-and-add checks for m = 0..120
    checked_ms = []
    for name, start, forms in (('x', X, forms_x), ('y', Y, forms_y)):
        for m in range(121):
            word = start.word(m)
            base_len = len(word)
            for t in range(12):
                assert word != word[::-1]
                assert len(word) == base_len + t // 2
                if m >= 6:
                    assert word == forms[t].word(m - t // 2)
                word = reverse_add(word)
            assert word == start.word(m + 3)
            if name == 'x':
                checked_ms.append(m)
        e.check(f'disjoint_phase4_{name}', forms[4].center[1] == ('1' if name == 'x' else '4'))
        e.check(f'disjoint_phase8_{name}', forms[8].center[2] == ('3' if name == 'x' else '2'))
    e.emit('recompute_max_m', max(checked_ms), note='Maximum family index m directly verified by integer arithmetic')

    # 4. Hand arithmetic checks
    w196 = base6(196)
    e.check('b6_196', w196 == '524')
    for _ in range(4):
        w196 = reverse_add(w196)
    pal_196_dec = int(w196, 6)
    e.check('pal_196', w196 == '44044' and w196 == w196[::-1] and pal_196_dec == 6076)
    e.emit('hand_196_pal_b6', w196, tex=w196, note='Base-6 palindrome reached from 196 in 4 steps')
    e.emit('hand_196_pal_dec', pal_196_dec, note='Decimal value of 44044_6')

    carry_sum = reverse_add('155540003')
    e.check('hand_carry_sum', carry_sum == '500025554')
    e.emit('hand_carry_sum', carry_sum, tex=carry_sum, note='Carry conveyor example sum 155540003_6 + 300045551_6')

    iter_1079_b6 = reverse_add('4555')
    iter_1079_dec = int(iter_1079_b6, 6)
    e.check('hand_1079', int('4555', 6) == 1079 and iter_1079_b6 == '14553' and iter_1079_dec == 2373)
    e.emit('hand_1079_next_b6', iter_1079_b6, tex=iter_1079_b6, note='First base-6 iterate of 4555_6')
    e.emit('hand_1079_next_dec', iter_1079_dec, note='Decimal value of 14553_6')

    # 5. Six-seed orbit lengths and exact counting through D = 150
    seeds = [f.word(i) for f in (X, Y) for i in range(3)]
    seed_lens = [len(s) for s in seeds]
    seed_len_sum = sum(seed_lens)
    e.check('seed_lens', seed_lens == [110, 112, 114, 108, 110, 112] and seed_len_sum == 666)
    words = set()
    for seed in seeds:
        word = seed
        while len(word) <= 150:
            assert word != word[::-1] and word not in words
            words.add(word)
            word = reverse_add(word)
    count_at_113 = sum(len(word) <= 113 for word in words)
    checked_ds = []
    for d in range(107, 151):
        measured = sum(len(word) <= d for word in words)
        assert measured == sum(2 * max(0, d + 1 - L) for L in seed_lens)
        if d >= 113:
            assert measured == 12 * (d - 110)
        checked_ds.append(d)
    e.emit('seed_len_sum', seed_len_sum, note='Sum of base-6 digit lengths of the six seeds')
    e.emit('count_at_113', count_at_113, note='Six-orbit count strictly below 6^113')
    e.emit('recompute_max_D', max(checked_ds), note='Maximum digit bound D verified directly')

    # 6. Positive BFS record and archived 399-necklace C sweep
    record = json.loads((OUTDIR / 'search-record.json').read_text(encoding='utf-8'))
    level_sizes = [int(size) for size in record['levels'].split(',')]
    peak_frontier = max(level_sizes)
    peak_depth = level_sizes.index(peak_frontier)
    e.check(
        'bfs_record',
        record['base'] == 6 and record['found'] == 1 and record['verified']
        and record['states'] == 287670768 and record['center_len'] == 49
        and peak_frontier == 18363662 and peak_depth == 44
        and ''.join(record['x0'].split(',')) == X.word(record['n']),
    )
    e.emit('bfs_states', int(record['states']), note='Distinct states registered in positive BFS run')
    e.emit('bfs_peak_frontier', peak_frontier, note='Peak frontier size in positive BFS run')
    e.emit('bfs_peak_depth', peak_depth, note='Mirror depth of peak BFS frontier')
    e.emit('bfs_mirror_pairs', int(record['center_len']), note='Closing mirror-pair depth of center M')

    sched_counts = [schedule_count(p) for p in range(2, 13)]
    records = {}
    for member_name, member_bytes in iter_tar_gz_members(OUTDIR / 'sweep.tar.gz'):
        if not re.fullmatch(r'sweep/b6-[01]+\.json', member_name):
            continue
        rec = json.loads(member_bytes.decode('utf-8'))
        word = rec['ov']
        assert rec['base'] == 6 and rec['outer_complete'] == 1 and rec['outer_stopped'] == 0
        records[word] = rec
    total_necklaces = len(records)
    necklaces_le11 = sum(sched_counts[:-1])
    necklaces_eq12 = sched_counts[-1]
    alternating = records.pop('01' * 6)
    exhausted_schedules = len(records)
    signals = alternating['signals']
    incomplete = [s for s in signals if not s['complete']]
    state_cap = incomplete[0]['states']
    e.check(
        'sweep_archive',
        total_necklaces == 399 and necklaces_le11 == 220 and necklaces_eq12 == 179
        and exhausted_schedules == 398 and len(signals) == 8 and len(incomplete) == 2
        and all(s['states'] == 30000000 for s in incomplete),
    )
    e.emit('sweep_total', total_necklaces, note='Positive even-weight binary overflow necklaces for 2 <= P <= 12')
    e.emit('sweep_le11', necklaces_le11, note='Overflow necklaces for 2 <= P <= 11')
    e.emit('sweep_eq12', necklaces_eq12, note='Overflow necklaces for P = 12')
    e.emit('sweep_exhausted', exhausted_schedules, note='Exhausted overflow schedules with zero solutions')
    e.emit('sweep_cap', int(state_cap), note='Per-signal BFS state cap in archived C sweep')

    # Figure 1 x(9) -> x(12) length check
    e.emit('fig1_len_start', len(X.word(9)), note='Base-6 digit length of x(9)')
    e.emit('fig1_len_end', len(X.word(12)), note='Base-6 digit length of x(12)')

    e.save()


if __name__ == '__main__':
    main()
