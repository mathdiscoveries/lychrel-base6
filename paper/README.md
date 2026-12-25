# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/figures/make_figures.py` | Generate print-ready 300-DPI body figures for lychrel-base-6-families. | not named in the text | 4 s |
| `paper/figures/make_hero.py` | Generate 1:1 print-scale 300-DPI panoramic Page-1 Hero Graphic for lychrel-base-6-families. | not named in the text | 3 s |
| `paper/recompute.py` | Exact arithmetic verifier for lychrel-base-6-families Draft 6. | Sections 1, 3, 7 | not run for this page |
| `paper/search/tworun.py` | Two-run self-similar cycles of reverse-and-add, decided by automata. | not named in the text | not run for this page |
| `paper/search/tworun_c.c` | tworun_c.c: the outer and center automata of tworun.py, compiled. | not named in the text | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 10: C sweep (399 necklaces) & 287.7M-state BFS | by the program, not in Lean | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
They need Python 3 and matplotlib, numpy.
The programs in C need a C compiler.

The paper also names files that are not here. Not complete, or not here at all: `lean/LychrelBase6/`.

These files belong to the edition 2026-12-20-v10 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. Every file is the original the paper was built with.
