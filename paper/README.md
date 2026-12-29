# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact arithmetic and archive verifier for lychrel-base-6-families. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/recompute.py` | Exact arithmetic verifier for lychrel-base-6-families Draft 6. | Sections 1, 3, 7 | 1 s |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 10: C sweep (399 necklaces) & 287.7M-state BFS | The full claim relies on a certificate. External C archives (287.7M states beyond Lean). | `paper/recompute.py` (Standalone exact arithmetic checker and archive verifier for search-record.json and sweep.tar.gz (Proposition 10).) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.15.
The Python import scan found no third-party imports.

## Copies with changes

Programs supplied with changes:

- `recompute.py`: a copy; the Python box of Section 1 is written into this copy word for word, because the source of the paper is not in this folder. SHA-256 of the original: `69be1c8a195a0c0cec2fcff44fd43517b3769bcae76dc9d07b6025fb5f2a45af`; of this copy: `c5e96cd476024760b45bc02e5203bdac8d97bb84a27adc6c43a9a2e24c5fd67d`.

These files belong to the edition 2026-12-25-v11 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `29d272268498d69aedebb7d1f03df006f7a498607b02be4e874993e629784cee`; of this copy: `496478258f63124fb90acec4f393ad2f6d76f79d52f3254dd296ec1c98293b7c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
