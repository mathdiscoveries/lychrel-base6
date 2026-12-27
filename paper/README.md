# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact arithmetic and archive verifier for lychrel-base-6-families. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/recompute.py` | Exact arithmetic verifier for lychrel-base-6-families Draft 6. | Sections 1, 3, 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 10: C sweep (399 necklaces) & 287.7M-state BFS | by the program, not in Lean | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
They need Python 3 and no other package.

These files belong to the edition 2026-12-25-v11 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `29d272268498d69aedebb7d1f03df006f7a498607b02be4e874993e629784cee`; of this copy: `496478258f63124fb90acec4f393ad2f6d76f79d52f3254dd296ec1c98293b7c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
