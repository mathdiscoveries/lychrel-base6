# `LychrelBase6`: Formalization of Two Infinite Families of Base-6 Lychrel Numbers

Unconditional Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the results of the companion paper *Two Infinite Families of Base-6 Lychrel Numbers: Carry Proofs and Six-Orbit Counts* (https://mathdiscoveries.org/results/lychrel-base-6-families; Theorems 1 and 2 and Corollary 3 in Section 1, Lemma 4 in Section 2, and Theorem 5, Proposition 6, Theorems 7 and 8 and Corollary 9 in Section 3): two disjoint, strictly increasing infinite families `x(m)` (carry signal `010101010101`) and `y(m)` (carry signal `101010101010`) of natural numbers that never reach a base-6 palindrome under repeated reverse-and-add (`T(n) = n + rev_6(n)`), together with base-6 digit-complement duality (`d ↦ 5 - d`), the general base-`B` center-automaton complement isomorphism `φ`, exact six-seed forward-orbit decomposition and pairwise disjointness, and explicit quantitative counting lower bounds (`12 * (D - 110)` distinct base-6 Lychrel numbers below `6^D` for all `D ≥ 113`).

## Main Results Formalized

Working directly on `ℕ` via Mathlib's canonical `Nat.digits 6` and `Nat.ofDigits 6`, define:
- `rev6 n := Nat.ofDigits 6 (Nat.digits 6 n).reverse`
- `revAdd6 n := n + rev6 n`
- `IsPalindrome6 n := (Nat.digits 6 n).reverse = Nat.digits 6 n`
- `IsLychrel6 n := ∀ j : ℕ, ¬ IsPalindrome6 (revAdd6^[j] n)` (stronger than both `j ≥ 0` and `j ≥ 1` conventions; the `j ≥ 1` corollary `IsLychrel6.no_pal_pos` is proved explicitly).

1. **Base-6 Digit-List Bridge & Hand Checks (`Defs.lean`, 27 theorems)**:
   - Exact correspondence between valid MSB-first base-6 digit lists (`ValidMSB6`) and `Nat.digits 6` / `Nat.ofDigits 6` (`digits_ofDigits6MSB`, `ofDigits6MSB_inj`, `ofDigits6MSB_lt_of_length_lt`).
   - Column-by-column base-6 addition (`addLSB6Aux`, `revAddMSB6`) faithfully computes `revAdd6` (`ofDigits6MSB_revAddMSB6`, `revAddMSB6_valid`, `digits_revAdd6_ofDigits6MSB`, `revAdd6_iterate_ofDigits6MSB`, `isPalindrome6_revAdd6_iterate_ofDigits6MSB`).
   - Hand checks of two worked examples in the companion paper (the first iterate of `1079` quoted in Conjecture 11, and the `196` example in Section 1): `rev6 1079 = 1294`, `revAdd6 1079 = 2373` (`4555_6 + 5554_6 = 14553_6`), and `revAdd6^[4] 196 = 6076` (`524_6` reaches palindrome `44044_6` in 4 steps).
2. **Lemma C, Lemma S, and Carry-Automaton Engine (`CarryEngine.lean`, 21 theorems)**:
   - **Lemma C (`carry_pair_sum_five`; the carry conveyor identity used in the proof of the companion paper's Lemma 4)**: for `h + l = 5` and `c ≤ 1`, `(h + l + c) % 6 = if c = 0 then 5 else 0` and `(h + l + c) / 6 = c`; lifted to `k` consecutive run columns (`addLSB6Aux_replicate`).
   - **Lemma S (`stepForm_sound`; the companion paper's Lemma 4)**: for every valid two-run form `F` (`ValidForm F`) and every `k : ℕ` satisfying `(stepForm F).2 = true → 1 ≤ k` (allowing `k = 0` only when the symbolic step reports no overflow), the computable symbolic step `stepForm : Form → Form × Bool` satisfies `revAdd6 (formVal F k) = formVal (stepForm F).1 (if (stepForm F).2 then k - 1 else k)`.
   - **Non-palindrome invariant (`form_not_palindrome`)**: every valid `Form` (`|A| = |Z|`, `h + l = 5`) with `k ≥ 1` is non-palindromic because the mirror positions at index `|A|` from top and `|Z|` from bottom hold `h` and `l`, and `h + l = 5` is odd so `h ≠ l`.
   - Multi-step symbolic chain soundness (`checkSymbolicPattern_sound`, `checkSymbolicPattern_of_chain`), exact run regrouping (`formVal_regroup`), direct finite-case soundness (`directCycle_sound`), and period-shift induction (`lychrel6_of_period_shift`).
3. **Both Infinite Families `x(m)` and `y(m)` (`Families.lean`, 26 theorems)**:
   - **Family 1 (`xFam m`, `110 + 2m` base-6 digits, signal `010101010101`)**:
     - `xFam_step12 : ∀ m : ℕ, revAdd6^[12] (xFam m) = xFam (m + 3)`
     - `xFam_no_pal_lt12 : ∀ m : ℕ, ∀ t < 12, ¬ IsPalindrome6 (revAdd6^[t] (xFam m))`
     - `xFam_lychrel : ∀ m : ℕ, IsLychrel6 (xFam m)` (and `xFam_lychrel_pos` for `j ≥ 1`)
     - `xFam_strictMono : StrictMono xFam`
     - `xFam_zero_eq : xFam 0 = 10597199767879923759424316990930862796672101123713351165673551415976972661719017382131`
   - **Family 2 (`yFam m`, `108 + 2m` base-6 digits, signal `101010101010`, complement center `yM_eq_complement_xM`)**:
     - `yFam_step12 : ∀ m : ℕ, revAdd6^[12] (yFam m) = yFam (m + 3)`
     - `yFam_no_pal_lt12 : ∀ m : ℕ, ∀ t < 12, ¬ IsPalindrome6 (revAdd6^[t] (yFam m))`
     - `yFam_lychrel : ∀ m : ℕ, IsLychrel6 (yFam m)` (and `yFam_lychrel_pos` for `j ≥ 1`)
     - `yFam_strictMono : StrictMono yFam`
     - `yFam_zero_eq : yFam 0 = 293400065643122906317218502532643307621072769521307830691373332756338351497087823275`
   - **Disjointness & Infinitude**:
     - `xFam_disjoint_yFam : ∀ m n : ℕ, xFam m ≠ yFam n`
     - `infinite_lychrel6 : Set.Infinite {n : ℕ | IsLychrel6 n}`
4. **Complement Duality, Center-Automaton Isomorphism `φ`, Six-Seed Orbits, and Counting (`DualityAndCounting.lean`, 81 theorems)**:
   - **Base-6 Digit-Complement Duality (`compDigit6 d = 5 - d`, `compList6`)**:
     - Column identity `(5 - a) + (5 - b) + (1 - c) = 11 - (a + b + c)` (`column_complement_duality`), run swap `(5^m, 0^m) ↔ (0^m, 5^m)` (`compList6_runs_swap`), multi-column carry/digit inversion (`addLSB6Aux_compList6`, `center_block_complement_duality`), symbolic `Form` center duality (`stepForm_center_duality`), and verification across all 12 rows of `xChain` and `yChain` that `M_y^{(t)} = compList6 M_x^{(t)}` with opposite interior carry signals `010101010101` vs `101010101010` (`xChain_yChain_center_duality`, `stepFormN_xForm0_yForm0_duality`, `xForms_yForms_carry_signals`, `stepFormN_carries_duality`).
   - **General Base-`B` Center-Automaton Complement Isomorphism `φ` (the companion paper's Proposition 6, Section 3)**:
     - Formalizes the two-run center automaton over any base `B ≥ 2` (`PhaseState`, `CenterNode`, `startCenterNode`, `fullColumn`, `advanceAux`, `centerEdge`, `CenterPath`, `closes`) and proves start-node equivariance (`startCenterNode_phi`), edge and path isomorphism (`centerEdge_phi`, `centerPath_phi`; the path isomorphism is the companion paper's Proposition 6 and the compared statement), and closure equivalence for both parities (`closes_phi`); `startCenterNode_phi` and `closes_phi` are supporting library lemmas, not compared.
   - **Exact Base-6 Digit Lengths & Six-Seed Forward-Orbit Structure**:
     - Strict monotonicity of forward trajectories `t ↦ revAdd6^[t] n` for all `n ≥ 1` (`revAdd6_iterate_strictMono`) and Lychrel forward-invariance (`IsLychrel6.iterate`).
     - Exact canonical `Nat.digits 6` staircase lengths `(Nat.digits 6 (revAdd6^[t] (xFam m))).length = 110 + 2 * m + t / 2` and `(Nat.digits 6 (revAdd6^[t] (yFam m))).length = 108 + 2 * m + t / 2` for all `m, t : ℕ` (`digits6_xFam_length`, `digits6_yFam_length`, `digits6_iterate_xFam_length`, `digits6_iterate_yFam_length`), with tight power-of-6 bounds (`xFam_pow_bounds`, `yFam_pow_bounds`, `iterate_xFam_pow_bounds`, `iterate_yFam_pow_bounds`).
     - Six-root orbit generation (`xFam_iterate_twelve_mul`, `yFam_iterate_twelve_mul`, `xFam_eq_seed_iterate`, `yFam_eq_seed_iterate`) and complete pairwise disjointness of all six infinite forward trajectories `{revAdd6^[t] (xFam r)}` and `{revAdd6^[t] (yFam r)}` (`r ∈ {0, 1, 2}`) (`xSeed_orbits_inj`, `ySeed_orbits_inj`, `xFam_orbit_ne_yFam_orbit`, `xSeed_trajectories_disjoint`, `ySeed_trajectories_disjoint`, `xFam_yFam_trajectories_disjoint`, `sixSeedMap_injective`).
   - **Explicit Quantitative Counting Lower Bounds**:
     - Exact finite witness `familyOrbitsFinset D` strictly below `6^D` of cardinality `12 * (D - 110)` for all `D ≥ 113` (`familyOrbitsFinset_card_of_ge`, `familyOrbitsFinset_card_even`, `familyOrbitsFinset_card_period`), yielding `12 * (D - 110) ≤ Set.ncard {n : ℕ | n ≤ 6 ^ D ∧ IsLychrel6 n}` (`lychrel6_ncard_le_pow_ge`), `max 10 (24 * N) ≤ Set.ncard {n : ℕ | n ≤ 6 ^ (110 + 2 * N) ∧ IsLychrel6 n}` (`lychrel6_ncard_le_pow_110_add_two_mul`), and `max 10 (72 * k) ≤ Set.ncard {n : ℕ | n ≤ 6 ^ (110 + 6 * k) ∧ IsLychrel6 n}` (`lychrel6_ncard_le_pow_110_add_six_mul`).

## File Layout

- `LychrelBase6.lean` — Root library re-exporting all modules.
- `LychrelBase6/Defs.lean` — Natural-number base-6 Lychrel definitions (`rev6`, `revAdd6`, `IsPalindrome6`, `IsLychrel6`), `Nat.digits 6` / `Nat.ofDigits 6` bridge, column-by-column base-6 addition (`addLSB6Aux`, `revAddMSB6`), and the `1079` and `196` hand checks.
- `LychrelBase6/CarryEngine.lean` — `Form` templates, **Lemma C** (`carry_pair_sum_five`), **Lemma S** (`stepForm_sound`), non-palindrome invariant (`form_not_palindrome`), symbolic multi-step soundness (`stepFormN_sound`, `checkSymbolicPattern_sound`, `checkSymbolicPattern_of_chain`), run regrouping (`formVal_regroup`), finite-case checker (`directCycle_sound`), and period-shift induction (`lychrel6_of_period_shift`).
- `LychrelBase6/Families.lean` — Exact digit templates (`xForm0`, `yForm0`) and 12-row symbolic orbits (`xChain`, `yChain`), direct kernel verification for `m = 0..5`, symbolic verification for `m ≥ 6`, and main Lychrel theorems for `xFam` and `yFam`.
- `LychrelBase6/DualityAndCounting.lean` — Base-6 column/block/`Form` complement duality, general base-`B` center-automaton complement isomorphism `φ`, exact staircase digit lengths, six-seed forward-orbit decomposition and pairwise disjointness, and explicit quantitative counting lower bounds (`familyOrbitsFinset`, `Set.ncard`).
- `LychrelBase6/Verify.lean` — Kernel axiom audit (`#print axioms`) on the 155 explicitly listed library declarations across `Defs.lean`, `CarryEngine.lean`, `Families.lean`, and `DualityAndCounting.lean` (excluding the 87 `Sanity.lean` witness and test theorems and 1 helper definition).
- `LychrelBase6/Sanity.lean` — Pure-kernel definition sanity tests and hypothesis-satisfiability witnesses for `Challenge.lean`.
- `LychrelBase6/receipt.json` — Kernel-bound verification receipt (full archive at https://mathdiscoveries.org/results/lychrel-base-6-families).

## Theorem-to-Lean Mapping

| English statement (companion paper) | Lean declaration | Module |
|---|---|---|
| Base-6 reversal `rev_6(n)`, reverse-and-add `T(n)`, palindrome predicate, Lychrel predicate (`j ≥ 0` and `j ≥ 1` corollary) | `rev6`, `revAdd6`, `IsPalindrome6`, `IsLychrel6`, `IsLychrel6.no_pal_pos` | `Defs.lean` |
| Exact bridge between valid MSB-first base-6 digit lists and `Nat.digits 6` / `Nat.ofDigits 6` (bijection, injectivity, length monotonicity) | `digits_ofDigits_validLSB6`, `digits_ofDigits6MSB`, `isPalindrome6_ofDigits6MSB`, `ofDigits6MSB_inj`, `ofDigits6MSB_lt_of_length_lt` | `Defs.lean` |
| Column-by-column base-6 addition computes `revAdd6` and preserves validity across arbitrary iterates | `ofDigits6_addLSB6Aux`, `addLSB6Aux_append`, `ofDigits6MSB_revAddMSB6`, `revAddMSB6_valid`, `digits_revAdd6_ofDigits6MSB`, `revAdd6_iterate_ofDigits6MSB`, `isPalindrome6_revAdd6_iterate_ofDigits6MSB` | `Defs.lean` |
| Hand checks: `4555_6 + 5554_6 = 14553_6` (`1079 + 1294 = 2373`) and `196 = 524_6` reaches palindrome `44044_6 = 6076` in 4 steps | `rev6_1079`, `revAdd6_1079`, `digits6_2373`, `revAdd6_four_196`, `isPalindrome6_revAdd6_four_196` | `Defs.lean` |
| **Lemma C** (carry conveyor belt): `h + l = 5`, `c ≤ 1` ⇒ `(h+l+c) % 6 = if c = 0 then 5 else 0` and `(h+l+c) / 6 = c`; lifted to `k` run columns | `carry_pair_sum_five`, `addLSB6Aux_replicate` | `CarryEngine.lean` |
| **Lemma S** (symbolic step for valid forms): for every `ValidForm F` and `k : ℕ` with `(F', ov) = stepForm F` and `ov = true → 1 ≤ k` (allowing `k = 0` only when `ov = false`), `revAdd6 (formVal F k) = formVal F' (if ov then k - 1 else k)` | `stepForm`, `stepForm_eval`, `stepForm_sound` | `CarryEngine.lean` |
| **Non-palindrome lemma**: any valid `Form` with `h + l = 5` and `k ≥ 1` is not a base-6 palindrome | `form_not_palindrome` | `CarryEngine.lean` |
| Multi-step symbolic soundness, witnessed chain bridge, run regrouping, direct finite-case soundness, and period-shift induction | `stepFormN_sound`, `stepFormN_no_pal`, `checkSymbolicPattern_sound`, `checkSymbolicPattern_of_chain`, `evalForm_regroup`, `formVal_regroup`, `directCycle_sound`, `lychrel6_of_period_shift` | `CarryEngine.lean` |
| **Family 1 (`x(m)`) & Family 2 (`y(m)`)**: 12-step cycles `T^12(x(m)) = x(m + 3)`, `T^12(y(m)) = y(m + 3)` and unconditional `IsLychrel6` for ALL `m ≥ 0` | `xFam_step12`, `xFam_no_pal_lt12`, `xFam_lychrel`, `yFam_step12`, `yFam_no_pal_lt12`, `yFam_lychrel`, `xFam_disjoint_yFam`, `infinite_lychrel6` | `Families.lean` |
| **Base-6 Digit-Complement Duality**: `(5-a)+(5-b)+(1-c) = 11-(a+b+c)`, center self-addition & `stepForm` center duality, 12-row `xChain`/`yChain` center & carry-signal duality (`010101010101` vs `101010101010`) | `column_complement_duality`, `addLSB6Aux_compList6`, `center_block_complement_duality`, `stepForm_center_duality`, `xChain_yChain_center_duality`, `stepFormN_xForm0_yForm0_duality`, `xForms_yForms_carry_signals`, `stepFormN_carries_duality` | `DualityAndCounting.lean` |
| **Center-Automaton Complement Isomorphism `φ`**: for any `B ≥ 2`, `φ` preserves valid center-automaton paths bijectively (the companion paper's Proposition 6, compared as `centerPath_phi`); the supporting library lemmas `startCenterNode_phi` (`φ` maps `S(c)` to `S(1 - c)`) and `closes_phi` (closure equivalence) are proved here but not compared | `sum_complement_div_mod`, `startCenterNode_phi`, `mem_fullColumn_phi`, `centerEdge_phi`, `centerPath_phi` (compared, Proposition 6), `closes_phi` | `DualityAndCounting.lean` |
| **Exact Digit Lengths & Six-Seed Orbit Structure**: `L_t = L_0 + ⌊t/2⌋`, strict monotonicity of `revAdd6^[t] n`, six-root orbit generation (`r ∈ {0, 1, 2}`), and complete pairwise disjointness of all six trajectories | `revAdd6_iterate_strictMono`, `IsLychrel6.iterate`, `digits6_xFam_length`, `digits6_yFam_length`, `digits6_iterate_xFam_length`, `digits6_iterate_yFam_length`, `xFam_iterate_twelve_mul`, `yFam_iterate_twelve_mul`, `xSeed_orbits_inj`, `ySeed_orbits_inj`, `xFam_orbit_ne_yFam_orbit`, `sixSeedMap_injective` | `DualityAndCounting.lean` |
| **Quantitative Counting Lower Bounds**: `12 * (D - 110)` distinct base-6 Lychrel numbers `< 6^D` (`D ≥ 113`), `max 10 (24 * N)` up to `6^(110 + 2N)`, `max 10 (72 * k)` up to `6^(110 + 6k)` | `familyOrbitsFinset_card_of_ge`, `lychrel6_ncard_lt_pow_ge`, `lychrel6_ncard_le_pow_ge`, `lychrel6_ncard_le_pow_110_add_two_mul`, `lychrel6_ncard_le_pow_110_add_six_mul` | `DualityAndCounting.lean` |

## Trust Boundary

- **Axioms**: The 155 explicitly listed library declarations across `Defs.lean`, `CarryEngine.lean`, `Families.lean`, and `DualityAndCounting.lean` audited in `Verify.lean` (excluding the 87 `Sanity.lean` witness and test theorems and 1 helper definition) depend ONLY on Lean 4's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) — many computational lemmas use only a subset of those standard axioms (or none). Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are absent).
- **Zero unproved hypotheses or external certificates**: All computations (`xChain`, `yChain`, small cases `m = 0..5`, carry signals, and base-10 values `x(0)`, `y(0)`) are verified inside the Lean 4 kernel itself by definitional reduction (`decide`), with zero external oracles or assumed parameters.
- **Scope note**: This formalization proves unconditionally the base-6 Lychrel property, exact orbit structure, complement duality, general base-`B` center-automaton complement isomorphism `φ`, and quantitative counting lower bounds for `x(m)` and `y(m)` (`m ≥ 0`). It makes no claim about base 6's smallest unproved suspect `1079` (`4555_6`), nor about base 10 (`196`), nor about the external bounded C sweep and center search of the companion paper's Proposition 10, which sit outside Lean.
