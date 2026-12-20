# Two Infinite Families of Base-6 Lychrel Numbers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490763.svg)](https://doi.org/10.5281/zenodo.24490763)

Unconditional Lean 4 (`v4.35.0`) formalization of two explicit, strictly
increasing, pairwise disjoint infinite families of base-6 Lychrel numbers
under repeated base-6 reverse-and-add $T(n) = n + \operatorname{rev}_6(n)$.

## Main results (`Challenge.lean`)

- `LychrelBase6.infinite_lychrel6`: infinitely many base-6 Lychrel numbers exist.
- `LychrelBase6.xValue_lychrel`, `xValue_step12`, `xValue_strictMono`:
  Family 1 ($110 + 2m$ base-6 digits, smallest member $x(0)$ with 86 decimal digits,
  evaluated in `LychrelBase6/Families.lean` as `xFam_zero_eq`)
  satisfies $T^{12}(x(m)) = x(m + 3)$ and never hits a base-6 palindrome.
- `LychrelBase6.yValue_lychrel`, `yValue_step12`, `yValue_strictMono`:
  Family 2 ($108 + 2m$ base-6 digits, smallest member $y(0)$ with 84 decimal digits,
  evaluated in `LychrelBase6/Families.lean` as `yFam_zero_eq`)
  satisfies $T^{12}(y(m)) = y(m + 3)$ and never hits a base-6 palindrome.
- `LychrelBase6.xValue_disjoint_yValue`: $x(m) \neq y(n)$ for all $m, n \in \mathbb{N}$.

The other 11 compared theorems state the companion paper's main results in full:

- `LychrelBase6.xFam_cycle_and_no_pal` (Theorem 1) and `LychrelBase6.yFam_cycle_and_no_pal` (Theorem 2).
- `LychrelBase6.sixSeedMap_pos_and_lychrel` (Corollary 3).
- `LychrelBase6.stepForm_sound` (Lemma 4).
- `LychrelBase6.stepFormN_xForm0_yForm0_duality` and `LychrelBase6.stepFormN_xForm0_yForm0_overflows` (Theorem 5).
- `LychrelBase6.centerPath_phi` (Proposition 6).
- `LychrelBase6.sixSeedMap_injective` (Theorem 7).
- `LychrelBase6.mem_familyOrbitsFinset_iff` and `LychrelBase6.familyOrbitsFinset_card_of_ge` (Theorem 8).
- `LychrelBase6.lychrel6_ncard_lt_pow_ge` (Corollary 9).

## Verification

```sh
lake exe cache get
lake build
lake env lean LychrelBase6/Verify.lean
```

`LychrelBase6/Verify.lean` runs 155 explicit `#print axioms` queries across
listed public theorems of the `LychrelBase6` library (including the 10
library-defined declarations of `comparator.json`, omitting separate queries
for private proof lemmas); `LychrelBase6/receipt.json` separately records
kernel axiom checks for the 9 declarations defined in `Solution.lean`
(together covering all 19 compared theorems). All audited declarations use
only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`),
with zero `sorry` outside `Challenge.lean` and zero `native_decide`.
`Challenge.lean` intentionally holds `sorry` placeholders (19 of 19 compared
theorems) for Palomar Comparator.

Prepared for submission to the [Palomar Registry](https://submit.palomar-registry.org/).
Companion paper, which states and proves every compared statement: <https://mathdiscoveries.org/results/lychrel-base-6-families>.

Coverage by this package's Palomar comparison: of the companion paper's 9 core main results (Theorems 1, 2, 5, 7 and 8, Corollaries 3 and 9, and Proposition 6, plus the external search Proposition 10 by certificate only), 8 core main results together with supporting Lemma 4 (9 of 10 tracked proved claims) are stated in `Challenge.lean` and listed for Palomar Comparator comparison through the 19 of 19 theorems in `comparator.json` (with the fixed-numeral evaluations `xFam_zero_eq` and `yFam_zero_eq` proved in `LychrelBase6/Families.lean` as library witness checks rather than compared theorems); Proposition 10 is by certificate only; Conjecture 11 is open and not counted.

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Y. Kusayama**, *"dew-web/lychrel-self-similar"* ((external online repository)) — Finite-state carry-automaton formulation whose October 2026 search reached the two base-6 period-12 cases up to 16,777,216 states ("CAPACITY EXCEEDED (inconclusive)"); our search reimplemented the method from its written description and located the center at 287,670,768 states.
- **David Seal**, *"Sporadic solutions for reverse-sum iterations"* (`https://www.mathpages.com/home/dseal.htm`).
- **R. S. Kuitché** (2023), *"On the Construction of Some Lychrel Numbers"* (`https://doi.org/10.21203/rs.3.rs-2659802/v1`) — Full text read (Research Square preprint, 24 pp.). Background reference cited in Section 5 of the companion paper; small-base sibling identities are conditional and the unconditional template specializes to base 4 without a base-6 construction.
- **R. S. Kuitché** (2024), *"Lychrel numbers in base 10: A probabilistic approach"* (`https://doi.org/10.4236/apm.2024.148037`) — Full text read (*Advances in Pure Mathematics* 14 (2024), no. 8, 667–694). Background sequel cited in Section 5 of the companion paper; republishes conditional small-base sibling identities without an unconditional base-6 witness.
- *"OEIS A060382: Smallest Lychrel number in base n"* (`https://oeis.org/A060382`).
- **K. S. Brown**, *"Self-Similar Reverse-Sum Sequences"* (MathPages `kmath312`, `mathpages.com`) — Primary source for the four-step self-similar modulo-3 obstruction for bases $B \equiv 1 \pmod 3$ reproduced in Section 4 of the companion paper (historical/mathematical background only; not a dependency of the Lean proofs).
- **Unattributed public-domain archive** (February 2016), *"Search for and classification of Lychrel numbers"* (`https://www.p196.org/files/lychrel842.zip`) — Search background report and Haskell implementation preceding the exterior/interior search split (restricted to at most two overflows, whereas $x(m)$ and $y(m)$ require six; not a dependency of the Lean proofs).
- **C. W. Trigg** (1973), *"Versum sequences in the binary system"* (*Pacific J. Math.* 47 (1973), no. 1, 263–275; `https://msp.org/pjm/1973/47-1/pjm-v47-n1-p25-p.pdf`) — Historical precedent for binary self-similar reverse-and-add trajectories (background only; not a dependency of the Lean proofs).
- **`taco-jpg/p196-algorithm`** (2026), *"Base-six exterior driver-period descent obstruction (PRs 417 and 436)"* (`https://github.com/taco-jpg/p196-algorithm/pull/436`) — Prior October 27, 2026 exterior-only Lean 4 formalization of a base-6 exterior driver-period descent counterexample (`Agent105.DriverPeriod.exterior_driver_period_descent_counterexample`), explicitly excluding any compatible center cycle or base-6 Lychrel certificate (background only; not a dependency of our Lean proofs).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
