# Two Infinite Families of Base-6 Lychrel Numbers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490763.svg)](https://doi.org/10.5281/zenodo.24490763)

Companion paper, verification archive, and prior-work search logs: <https://mathdiscoveries.org/results/lychrel-base-6-families>.

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization of two explicit, strictly
increasing, pairwise disjoint infinite families of base-6 Lychrel numbers
under repeated base-6 reverse-and-add $T(n) = n + \operatorname{rev}_6(n)$.

## Compared results (`Challenge.lean`)

All 9 Lean-proved main results of the companion paper (plus all 10 backward-compatible v1/v2 headline theorems, 21 compared theorems total):

### Companion-paper main results (9 of 10 in pure-kernel Lean 4)

- **Theorem 1** (`LychrelBase6.xFam_cycle_and_no_pal`): for all $m \ge 0$, $T^{12}(x(m)) = x(m + 3)$ and $T^t(x(m))$ is not a base-6 palindrome for any $0 \le t < 12$.
- **Theorem 2** (`LychrelBase6.yFam_cycle_and_no_pal`): for all $m \ge 0$, $T^{12}(y(m)) = y(m + 3)$ and $T^t(y(m))$ is not a base-6 palindrome for any $0 \le t < 12$.
- **Corollary 3** (`LychrelBase6.sixSeedMap_pos_and_lychrel`): every forward iterate $T^t(s_i)$ across the six seeds $(x(0), x(1), x(2), y(0), y(1), y(2))$ satisfies $T^t(s_i) \ge 1$ and is a base-6 Lychrel number.
- **Lemma 4 / Lemma S** (`LychrelBase6.stepForm_sound`): symbolic two-run carry-automaton step soundness for every valid `Form` $F$ and $k \ge 0$ ($k \ge 1$ on overflow).
- **Theorem 5** (`LychrelBase6.stepFormN_xForm0_yForm0_duality`, `LychrelBase6.stepFormN_xForm0_yForm0_overflows`): for all $0 \le t \le 12$, the $t$-th symbolic iterate of $y$ has base-6 complemented center block and run digits relative to $x$, with identical cumulative overflow count $\lfloor t / 2 \rfloor$.
- **Proposition 6** (`LychrelBase6.centerPath_phi`): for every base $B \ge 2$, the complement involution $\phi$ ($d \mapsto B - 1 - d$, $c \mapsto 1 - c$) preserves valid center-automaton paths bijectively.
- **Theorem 7** (`LychrelBase6.sixSeedMap_injective`): the six-seed forward-orbit map $(i, t) \mapsto T^t(s_i)$ on $\operatorname{Fin} 6 \times \mathbb{N}$ is injective (all six trajectories are pairwise disjoint).
- **Theorem 8** (`LychrelBase6.mem_familyOrbitsFinset_iff` and `LychrelBase6.familyOrbitsFinset_card_of_ge`): `familyOrbitsFinset D` consists of precisely the six-seed trajectory iterates strictly below $6^D$, and for every $D \ge 113$ has exact cardinality $12(D - 110)$.
- **Corollary 9** (`LychrelBase6.lychrel6_ncard_lt_pow_ge`): for every $D \ge 113$, at least $12(D - 110)$ natural numbers strictly below $6^D$ are base-6 Lychrel numbers.

### Preserved v1/v2 headline theorems

- `LychrelBase6.infinite_lychrel6`: infinitely many base-6 Lychrel numbers exist.
- `LychrelBase6.xValue_lychrel`, `xValue_step12`, `xValue_strictMono`, `xValue_zero_eq`:
  Family 1 ($110 + 2m$ base-6 digits, smallest member $x(0)$ with 86 decimal digits)
  satisfies $T^{12}(x(m)) = x(m + 3)$ and never hits a base-6 palindrome.
- `LychrelBase6.yValue_lychrel`, `yValue_step12`, `yValue_strictMono`, `yValue_zero_eq`:
  Family 2 ($108 + 2m$ base-6 digits, smallest member $y(0)$ with 84 decimal digits)
  satisfies $T^{12}(y(m)) = y(m + 3)$ and never hits a base-6 palindrome.
- `LychrelBase6.xValue_disjoint_yValue`: $x(m) \neq y(n)$ for all $m, n \in \mathbb{N}$.

## Verification

```sh
lake exe cache get
lake build
lake env lean LychrelBase6/Verify.lean
```

Every theorem uses only Lean's standard axioms (`propext`, `Quot.sound`,
`Classical.choice`), with zero `sorry` and zero `native_decide`.

Prepared for submission to the [Palomar Registry](https://submit.palomar-registry.org/),
where independent mechanical Lean checking and automated editorial review are performed.
Companion paper, which states and proves every compared statement: <https://mathdiscoveries.org/results/lychrel-base-6-families>.

Main results: 9 of 10 in pure-kernel Lean 4 (90%, all 9 compared in Palomar: Theorems 1, 2, 5, 7, 8, Corollaries 3 and 9, Lemma 4, Proposition 6; 1 of 10 certificate-only, Proposition 10 external 287.7M-state BFS sweep; 0 written-only; Conjecture 11 open and not counted). Abstract claims: 9 of 10 in pure-kernel Lean 4 (90%, all 9 compared in Palomar; 1 of 10 certificate-only, Proposition 10; Conjecture 11 open and not counted).

AI systems built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Yuki Kusayama**, *"Self-similar reverse-and-add cycles and a base-9 Lychrel family"* ([doi:10.5281/zenodo.23289049](https://doi.org/10.5281/zenodo.23289049)) — Kusayama's general base-B run lemma (runs with facing digits summing to B - 1 pass the carry unchanged, so one step maps A a^L C c^L E to A' r^(L-d) C' r'^(L-d) E' independently of L) is adapted here as Lemma 4 (stepForm_sound, base 6, equal outer widths with overflow regrouping). Its mirrored-run non-palindrome argument and symbolic-recurrence-plus- small-cases proof scheme underlie Theorems 1 and 2. Proposition 6 (centerPath_phi) is stated on a formalization of its two-run center automaton. Its October 2026 base-6 search reached both period-12 signals up to 16,777,216 states ("CAPACITY EXCEEDED (inconclusive)"); our search reimplemented the method from its written description and located the center at 287,670,768 states.
- **David Seal**, *"Sporadic solutions for reverse-sum iterations"* ([https://www.mathpages.com/home/dseal.htm](https://www.mathpages.com/home/dseal.htm))
- **Prior work**, *"OEIS A060382: Smallest Lychrel number in base n"* ([OEIS A060382](https://oeis.org/A060382))
