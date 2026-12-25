# Search for two-run cycles in base 6

**What the programs compute.** `tworun_c.c` searches, for one overflow pattern,
the carry automata of numbers with two runs of 0 and 5 that return to the same
form under reverse-and-add. `tworun.py` is the same search in Python.

**Which statement rests on them.** Proposition 10: the search over the 399
patterns of periods 2 to 12 and the search with 287,670,768 states that found
the seed. The theorems of the paper are proved in Lean and do not need them.

**How to run them.**

    cc -O2 -o tworun_c tworun_c.c
    ./tworun_c -m outer -b 6 -o 010101010101 -l 30000000
    ./tworun_c -m center -b 6 -o 010101010101 -c 110100110100 -l 30000000
    ./tworun_c -m center -b 6 -o 010101010101 -c 010101010101 -l 2000000000

**Expected output.** 1,336,492 states for the first command, 595,074 for the
second, 287,670,768 and `found=1` for the third. `sweep.tar.gz` and
`search-record.json` in the paper's folder hold the recorded numbers.

**Running time.** 13 seconds, a few seconds, and 30 minutes. The last one needs
a computer with much memory; it was run with 64 GB.

**What was rerun, on 25 December 2026.** The outer search for all 399 patterns, all 12
center searches of the record, and the large search, level by level. All state
counts are the recorded ones.
