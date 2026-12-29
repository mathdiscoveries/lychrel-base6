#!/usr/bin/env python3
"""Exact arithmetic verifier for lychrel-base-6-families Draft 7.

Executes the printed Section 1 Python box verbatim, verifies both 12-step
symbolic carry certificates, checks integer orbits for m = 0..120, verifies
all six-trajectory counts and collision-exclusion witnesses, and validates
the archived summary records search-record.json and sweep.tar.gz.
"""

# Standard Library
import argparse
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import re
import tarfile

OUTDIR = Path(__file__).resolve().parent
# The Python box printed in Section 1 of the paper, word for word.
SECTION_1_BOX = '''\
M = ('5120533331114012031402333345503345444504511114303'
     '0303402105410435042415533433154131110322133335011')
def b6(n):
    return str(n) if n < 6 else b6(n // 6) + str(n % 6)
seed = word = '133535' + M + '003443'
for _ in range(12):
    assert word != word[::-1]
    word = b6(int(word, 6) + int(word[::-1], 6))
assert word == '133535' + '555' + M + '000' + '003443'
'''

CENTER = (
    '5120533331114012031402333345503345444504511114303'
    '0303402105410435042415533433154131110322133335011'
)

X0_DEC = 10597199767879923759424316990930862796672101123713351165673551415976972661719017382131
Y0_DEC = 293400065643122906317218502532643307621072769521307830691373332756338351497087823275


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
    """Add equal-width base-6 words and preserve leading zeros."""
    assert len(first) == len(second)
    width = len(first)
    total = int(first, 6) + int(second, 6) + carry
    outgoing, remainder = divmod(total, 6 ** width)
    return base6(remainder).zfill(width), outgoing


@dataclass(frozen=True)
class Form:
    left: str
    high: str
    center: str
    low: str
    right: str

    def word(self, m):
        assert m >= 0
        return self.left + self.high * m + self.center + self.low * m + self.right

    def step(self):
        """Compute all three block sums; an overflow absorbs one column per run."""
        assert self.left[0] != '0' and len(self.left) == len(self.right)
        assert int(self.low) + int(self.high) == 5
        right, a = block_sum(self.right, self.left[::-1], 0)
        center, b = block_sum(self.center, self.center[::-1], a)
        left, c = block_sum(self.left, self.right[::-1], b)
        high, low = str(5 * (1 - b)), str(5 * (1 - a))
        if c:
            left, center, right = '1' + left, high + center, low + right
        return Form(left, high, center, low, right), (a, b, c)

    def regrouped(self):
        return Form(
            self.left + self.high * 6,
            self.high,
            self.high * 3 + self.center + self.low * 3,
            self.low,
            self.low * 6 + self.right,
        )


X = Form('133535', '5', CENTER, '0', '003443')
Y = Form('13343', '0', complement(CENTER), '5', '52443')


def certificate(start):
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


def check_word(form, m, forms):
    """Independent integer reverse-and-add verification of one 12-step cycle."""
    word = form.word(m)
    base_len = len(word)
    for t in range(12):
        assert word != word[::-1]
        assert len(word) == base_len + t // 2
        if m >= 6:
            assert word == forms[t].word(m - t // 2)
        word = reverse_add(word)
    assert word == form.word(m + 3)


def read_box():
    return SECTION_1_BOX


def schedule_count(period):
    necklaces = set()
    for bits in product('01', repeat=period):
        if bits.count('1') == 0 or bits.count('1') % 2:
            continue
        necklaces.add(min(bits[i:] + bits[:i] for i in range(period)))
    return len(necklaces)


def check_search_records(schedule_counts):
    records = {}
    with tarfile.open(OUTDIR / 'sweep.tar.gz') as archive:
        for member in archive:
            if not re.fullmatch(r'sweep/b6-[01]+\.json', member.name):
                continue
            record = json.load(archive.extractfile(member))
            word = record['ov']
            assert record['base'] == 6 and record['outer_complete'] == 1
            assert record['outer_stopped'] == 0 and word not in records
            assert member.name == f'sweep/b6-{word}.json'
            assert word.count('1') > 0 and word.count('1') % 2 == 0
            assert word == min(word[i:] + word[:i] for i in range(len(word)))
            records[word] = record

    for length, count in enumerate(schedule_counts, start=2):
        assert sum(len(word) == length for word in records) == count
    assert len(records) == sum(schedule_counts) == 399
    alternating = records.pop('01' * 6)
    assert sum(not record['signals'] for record in records.values()) == 396
    assert {word for word, record in records.items() if record['signals']} == {
        '0101',
        '01010101',
    }
    for record in records.values():
        assert all(s['complete'] == 1 and s['found'] == 0 for s in record['signals'])
    signals = alternating['signals']
    assert len(signals) == 8 and all(s['found'] == 0 for s in signals)
    incomplete = [s for s in signals if not s['complete']]
    assert {s['cin'] for s in incomplete} == {'01' * 6, '10' * 6}
    assert len(incomplete) == 2
    assert all(s['states'] == 30000000 for s in incomplete)
    print(
        'Archived sweep: all 399 inputs (220 for P=2..11, 179 for P=12), '
        '398 exhausted schedules, and both 30000000-state capped signals verified.'
    )


def check(skip_tex=False):
    if not __debug__:
        raise RuntimeError('Run this verifier without Python optimization.')

    assert len(CENTER) == 98
    assert int(X.word(0), 6) == X0_DEC and len(str(X0_DEC)) == 86
    assert int(Y.word(0), 6) == Y0_DEC and len(str(Y0_DEC)) == 84

    forms_x, carries_x = certificate(X)
    forms_y, carries_y = certificate(Y)
    assert (forms_x[1].left, forms_x[1].right) == ('522240', '543214')
    assert (forms_y[1].left, forms_y[1].right) == ('52212', '31214')
    assert carries_x == [(0, 1, 0), (1, 0, 1)] * 6
    assert carries_y == [(1, 0, 0), (0, 1, 1)] * 6
    assert all(complement(x.center) == y.center for x, y in zip(forms_x, forms_y))
    print('Symbolic 12-step return and center complement duality: exact.')
    print(f'x(0) base-10 ({len(str(X0_DEC))} digits): {X0_DEC}')
    print(f'y(0) base-10 ({len(str(Y0_DEC))} digits): {Y0_DEC}')

    for name, start, forms, carries in (
        ('x', X, forms_x, carries_x),
        ('y', Y, forms_y, carries_y),
    ):
        for m in range(121):
            check_word(start, m, forms)
        assert forms[4].center[1] == ('1' if name == 'x' else '4')
        assert forms[8].center[2] == ('3' if name == 'x' else '2')
        assert all(f.left[0] == '5' for f in forms[1:12:2])
    assert all(f.left[3] == ('4' if t % 2 == 0 else '1') for t, f in enumerate(forms_y))
    print('Integer orbits m = 0..120 (121 each, both families): all 12-step checks pass.')
    print('Disjointness witnesses: phase 4 center[1] = (1, 4); phase 8 center[2] = (3, 2); 4th digit 5 vs 4/1.')

    # Defs.lean also verifies the 1079 and 196 examples.
    # The first two sums are checked here.
    assert reverse_add('14') == '55'
    assert reverse_add('155540003') == '500025554'
    assert int('4555', 6) == 1079 and int('5554', 6) == 1294
    assert reverse_add('4555') == '14553' and int('14553', 6) == 2373
    w196 = base6(196)
    assert w196 == '524'
    for _ in range(4):
        w196 = reverse_add(w196)
    assert w196 == '44044' and w196 == w196[::-1] and int(w196, 6) == 6076
    print('Hand checks: 14+41=55, 155540003+300045551=500025554, 4555+5554=14553 (1079+1294=2373), 196=524_6 ->^4 44044_6=6076.')

    # Six-seed orbit injectivity and exact counting through D = 150
    seeds = [f.word(i) for f in (X, Y) for i in range(3)]
    assert [len(s) for s in seeds] == [110, 112, 114, 108, 110, 112]
    assert sum(len(s) for s in seeds) == 666
    words = set()
    for seed in seeds:
        word = seed
        while len(word) <= 150:
            assert word != word[::-1] and word not in words
            words.add(word)
            word = reverse_add(word)
    for d in range(107, 151):
        measured = sum(len(word) <= d for word in words)
        assert measured == sum(2 * max(0, d + 1 - len(s)) for s in seeds)
        if d >= 113:
            assert measured == 12 * (d - 110)
    print('Six-orbit counts for D = 107..150: exact match with 12(D - 110) for all D >= 113.')

    # Positive search record (archived summary validation)
    record = json.loads((OUTDIR / 'search-record.json').read_text(encoding='utf-8'))
    assert record['base'] == 6 and record['odd'] == 0 and record['found'] == 1
    assert record['complete'] == 1 and record['stopped'] == 0
    assert record['cin'] == '010101010101' and record['ov'] == '010101010101'
    assert record['verified'] and record['center_len'] == 49
    assert record['states'] == 287670768
    level_sizes = [int(size) for size in record['levels'].split(',')]
    assert len(level_sizes) == record['center_len'] + 1 == 50
    assert max(level_sizes) == 18363662 and level_sizes[44] == 18363662
    # Sum of completed frontier levels 0..49 is 287,397,488; the remaining
    # 273,280 registered states were generated during level-49 closure before halt.
    assert sum(level_sizes) == 287397488 and sum(level_sizes) <= record['states']
    assert ''.join(record['x0'].split(',')) == X.word(record['n'])
    print('Positive search record: 287670768 states, 49 mirror pairs (peak frontier 18363662 at depth 44), witness exact.')

    # Necklace counts and archived sweep
    schedule_counts = [schedule_count(p) for p in range(2, 13)]
    assert sum(schedule_counts[:-1]) == 220 and schedule_counts[-1] == 179
    print('Positive even-weight necklaces P = 2..12:', schedule_counts)
    check_search_records(schedule_counts)

    if not skip_tex:
        scope = {}
        exec(compile(read_box(), 'Section 1 box', 'exec'), scope)
        assert scope['seed'] == X.word(0) and scope['word'] == X.word(3)
        print('Printed Section 1 Python box executed verbatim: x(0) ->^12 x(3), zero palindromes.')
    print('ALL CHECKS PASSED.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '-t', '--skip-tex', action='store_true',
        help='skip executing the Python box of Section 1',
    )
    args = parser.parse_args()
    check(skip_tex=args.skip_tex)
