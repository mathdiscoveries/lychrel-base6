/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Base-6 Lychrel Numbers: Statement Surface (`Challenge`)

Complete statement surface for all 9 Lean-proved main results of the companion paper
(Theorems 1, 2, 5, 7, 8, Corollaries 3 and 9, Lemma 4, and Proposition 6), together with the
10 backward-compatible headline theorems of v1/v2.

Two explicit, strictly increasing, pairwise disjoint infinite families `xFam m` (`xValue m`) and
`yFam m` (`yValue m`) of natural numbers (`m : ℕ`) never reach a base-6 palindrome under repeated
base-6 reverse-and-add `T(n) = n + rev₆(n)`. Each family satisfies the exact period-12
self-similar recurrence `T^[12](x(m)) = x(m + 3)` and `T^[12](y(m)) = y(m + 3)`, with base-6
lengths `110 + 2m` and `108 + 2m` respectively, generating six pairwise disjoint forward
trajectories with exact count `12 * (D - 110)` strictly below `6 ^ D` for every `D ≥ 113`.
-/

@[expose] public section

namespace LychrelBase6

/-! ### Core Base-6 Reverse-and-Add Definitions -/

/-- Base-6 digit reversal of a natural number `n`.
Since `Nat.digits 6 n` is least-significant-digit-first, `(Nat.digits 6 n).reverse` places
the most-significant digit at the units position, so `Nat.ofDigits 6 (Nat.digits 6 n).reverse`
evaluates the reversed base-6 digit string. -/
def rev6 (n : ℕ) : ℕ :=
  Nat.ofDigits 6 (Nat.digits 6 n).reverse

/-- One base-6 reverse-and-add step: `T(n) = n + rev6 n`. -/
def revAdd6 (n : ℕ) : ℕ :=
  n + rev6 n

/-- A natural number `n` is a base-6 palindrome iff its canonical base-6 digit list equals
its own reversal. -/
def IsPalindrome6 (n : ℕ) : Prop :=
  (Nat.digits 6 n).reverse = Nat.digits 6 n

/-- A natural number `n` is a base-6 Lychrel number if no iterate `revAdd6^[j] n` (`j ≥ 0`)
is a base-6 palindrome. -/
def IsLychrel6 (n : ℕ) : Prop :=
  ∀ j : ℕ, ¬ IsPalindrome6 (revAdd6^[j] n)

/-- Evaluate a most-significant-digit-first base-6 digit list to a natural number via
`Nat.ofDigits 6`. -/
def ofDigits6MSB (ds : List ℕ) : ℕ :=
  Nat.ofDigits 6 ds.reverse

/-- Column-by-column base-6 addition of two equal-length LSB-first digit lists with incoming
carry `c`, returning `(sumDigitsLSB, carryOut)`. -/
def addLSB6Aux : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], [], c => ([], c)
  | a :: as, b :: bs, c =>
    let s := a + b + c
    let res := addLSB6Aux as bs (s / 6)
    (s % 6 :: res.1, res.2)
  | _, _, c => ([], c)

/-! ### Two-Run Carry Templates and Symbolic Step Engine (Lemma 4 & Theorem 5) -/

/-- A parameterized base-6 two-run digit template representing
`A ++ replicate k h ++ M ++ replicate k l ++ Z` in MSB-first order. -/
structure Form where
  A : List ℕ
  h : ℕ
  M : List ℕ
  l : ℕ
  Z : List ℕ
  deriving DecidableEq, Repr

/-- Instantiate a `Form` at run length `k` as an MSB-first base-6 digit list. -/
def evalForm (F : Form) (k : ℕ) : List ℕ :=
  F.A ++ List.replicate k F.h ++ F.M ++ List.replicate k F.l ++ F.Z

/-- Natural-number value of a `Form` instantiated at run length `k`. -/
def formVal (F : Form) (k : ℕ) : ℕ :=
  ofDigits6MSB (evalForm F k)

/-- Validity predicate for a `Form`: matching outer block lengths, non-empty `A` with nonzero
leading digit, all digits `< 6`, and facing run digits summing to `5`. -/
def ValidForm (F : Form) : Prop :=
  F.A.length = F.Z.length ∧
  F.A ≠ [] ∧
  F.A.head? ≠ some 0 ∧
  (∀ d ∈ F.A, d < 6) ∧
  F.h < 6 ∧
  (∀ d ∈ F.M, d < 6) ∧
  F.l < 6 ∧
  (∀ d ∈ F.Z, d < 6) ∧
  F.h + F.l = 5

/-- Finalize one symbolic step according to the top carry `c3`. -/
def finishStepForm (A' M' Z' : List ℕ) (h' l' : ℕ) : ℕ → Form × Bool
  | 0 => (⟨A', h', M', l', Z'⟩, false)
  | _ + 1 => (⟨1 :: A', h', h' :: M', l', l' :: Z'⟩, true)

/-- Computable symbolic reverse-and-add step on a `Form`, returning `(F', overflow)`. -/
def stepForm (F : Form) : Form × Bool :=
  match addLSB6Aux F.Z.reverse F.A 0 with
  | (zRev, c1) =>
    let l' := if c1 = 0 then 5 else 0
    match addLSB6Aux F.M.reverse F.M c1 with
    | (mRev, c2) =>
      let h' := if c2 = 0 then 5 else 0
      match addLSB6Aux F.A.reverse F.Z c2 with
      | (aRev, c3) => finishStepForm aRev.reverse mRev.reverse zRev.reverse h' l' c3

/-- Iterate `stepForm` `n` times, tracking `(currentForm, totalOverflowCount)`. -/
def stepFormN (F : Form) : ℕ → Form × ℕ
  | 0 => (F, 0)
  | n + 1 =>
    let prev := stepFormN F n
    let nxt := stepForm prev.1
    (nxt.1, prev.2 + if nxt.2 then 1 else 0)

/-! ### Explicit Base-6 Lychrel Families `x(m)` and `y(m)` -/

/-- Exact base-6 template of Family 1 (`110 + 2m` digits). -/
def xForm0 : Form where
  A := [1, 3, 3, 5, 3, 5]
  h := 5
  M := [5, 1, 2, 0, 5, 3, 3, 3, 3, 1, 1, 1, 4, 0, 1, 2, 0, 3, 1, 4, 0, 2, 3, 3, 3, 3, 4, 5, 5, 0,
        3, 3, 4, 5, 4, 4, 4, 5, 0, 4, 5, 1, 1, 1, 1, 4, 3, 0, 3, 0, 3, 0, 3, 4, 0, 2, 1, 0, 5, 4,
        1, 0, 4, 3, 5, 0, 4, 2, 4, 1, 5, 5, 3, 3, 4, 3, 3, 1, 5, 4, 1, 3, 1, 1, 1, 0, 3, 2, 2, 1,
        3, 3, 3, 3, 5, 0, 1, 1]
  l := 0
  Z := [0, 0, 3, 4, 4, 3]

/-- Family 1 (`x(m)` for `m ≥ 0`), having `110 + 2m` base-6 digits. -/
def xFam (m : ℕ) : ℕ :=
  formVal xForm0 m

/-- Exact base-6 template of Family 2 (`108 + 2m` digits). -/
def yForm0 : Form where
  A := [1, 3, 3, 4, 3]
  h := 0
  M := [0, 4, 3, 5, 0, 2, 2, 2, 2, 4, 4, 4, 1, 5, 4, 3, 5, 2, 4, 1, 5, 3, 2, 2, 2, 2, 1, 0, 0, 5,
        2, 2, 1, 0, 1, 1, 1, 0, 5, 1, 0, 4, 4, 4, 4, 1, 2, 5, 2, 5, 2, 5, 2, 1, 5, 3, 4, 5, 0, 1,
        4, 5, 1, 2, 0, 5, 1, 3, 1, 4, 0, 0, 2, 2, 1, 2, 2, 4, 0, 1, 4, 2, 4, 4, 4, 5, 2, 3, 3, 4,
        2, 2, 2, 2, 0, 5, 4, 4]
  l := 5
  Z := [5, 2, 4, 4, 3]

/-- Family 2 (`y(m)` for `m ≥ 0`), having `108 + 2m` base-6 digits. -/
def yFam (m : ℕ) : ℕ :=
  formVal yForm0 m

/-- Most-significant-digit-first base-6 expansion of Family 1 (`110 + 2m` digits):
`133535 ++ 5^m ++ M₁ ++ 0^m ++ 003443`. -/
def xDigits (m : ℕ) : List ℕ :=
  [1, 3, 3, 5, 3, 5] ++ List.replicate m 5 ++
    [5, 1, 2, 0, 5, 3, 3, 3, 3, 1, 1, 1, 4, 0, 1, 2, 0, 3, 1, 4, 0, 2, 3, 3, 3, 3, 4, 5, 5, 0,
     3, 3, 4, 5, 4, 4, 4, 5, 0, 4, 5, 1, 1, 1, 1, 4, 3, 0, 3, 0, 3, 0, 3, 4, 0, 2, 1, 0, 5, 4,
     1, 0, 4, 3, 5, 0, 4, 2, 4, 1, 5, 5, 3, 3, 4, 3, 3, 1, 5, 4, 1, 3, 1, 1, 1, 0, 3, 2, 2, 1,
     3, 3, 3, 3, 5, 0, 1, 1] ++
    List.replicate m 0 ++ [0, 0, 3, 4, 4, 3]

/-- Natural-number value of Family 1 at index `m : ℕ`. -/
def xValue (m : ℕ) : ℕ :=
  Nat.ofDigits 6 (xDigits m).reverse

/-- Most-significant-digit-first base-6 expansion of Family 2 (`108 + 2m` digits):
`13343 ++ 0^m ++ M₂ ++ 5^m ++ 52443`, where `M₂` is the base-6 digit complement `d ↦ 5 - d`
of `M₁`. -/
def yDigits (m : ℕ) : List ℕ :=
  [1, 3, 3, 4, 3] ++ List.replicate m 0 ++
    [0, 4, 3, 5, 0, 2, 2, 2, 2, 4, 4, 4, 1, 5, 4, 3, 5, 2, 4, 1, 5, 3, 2, 2, 2, 2, 1, 0, 0, 5,
     2, 2, 1, 0, 1, 1, 1, 0, 5, 1, 0, 4, 4, 4, 4, 1, 2, 5, 2, 5, 2, 5, 2, 1, 5, 3, 4, 5, 0, 1,
     4, 5, 1, 2, 0, 5, 1, 3, 1, 4, 0, 0, 2, 2, 1, 2, 2, 4, 0, 1, 4, 2, 4, 4, 4, 5, 2, 3, 3, 4,
     2, 2, 2, 2, 0, 5, 4, 4] ++
    List.replicate m 5 ++ [5, 2, 4, 4, 3]

/-- Natural-number value of Family 2 at index `m : ℕ`. -/
def yValue (m : ℕ) : ℕ :=
  Nat.ofDigits 6 (yDigits m).reverse

/-! ### Base-6 Complement Duality & General Base-`B` Center Automaton (Theorem 5 & Proposition 6) -/

/-- Base-6 digit complement `φ(d) = 5 - d`. -/
def compDigit6 (d : ℕ) : ℕ :=
  5 - d

/-- Digit-by-digit base-6 complement of a digit list. -/
def compList6 (ds : List ℕ) : List ℕ :=
  ds.map compDigit6

/-- Per-phase state `(a, r, p)` of the two-run carry automaton. -/
structure PhaseState where
  a : ℕ
  r : ℕ
  p : ℕ
  deriving DecidableEq, Repr

/-- Validity invariant for a phase state `(a, r, p)` under overflow flag `ovBit` in base `B`. -/
def ValidPhaseState (B : ℕ) (ovBit : Bool) (st : PhaseState) : Prop :=
  st.a ≤ 1 ∧ st.r ≤ 1 ∧ (if ovBit then st.p < B else st.p = 0)

/-- Action of the complement map `φ` on a single phase state. -/
def phiPhase (B : ℕ) (ovBit : Bool) (st : PhaseState) : PhaseState where
  a := 1 - st.a
  r := 1 - st.r
  p := if ovBit then B - 1 - st.p else 0

/-- Action of `φ` on a `P`-phase state vector aligned with overflow pattern `ov`. -/
def phiState (B : ℕ) (ov : List Bool) (σ : List PhaseState) : List PhaseState :=
  List.zipWith (phiPhase B) ov σ

/-- Action of `φ` on a digit column pair `(lo, hi)`. -/
def phiCol (B : ℕ) (κ : ℕ × ℕ) : ℕ × ℕ :=
  (B - 1 - κ.1, B - 1 - κ.2)

/-- Center-automaton node `(σ, β)` (`P` phase states and shift-register buffer of columns). -/
structure CenterNode where
  σ : List PhaseState
  β : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Validity predicate for a phase state vector `σ` over `(B, ov)`. -/
def ValidStateVec (B : ℕ) (ov : List Bool) (σ : List PhaseState) : Prop :=
  List.Forall₂ (ValidPhaseState B) ov σ

/-- Validity predicate for a `CenterNode` over `(B, ov)`. -/
def ValidCenterNode (B : ℕ) (ov : List Bool) (nd : CenterNode) : Prop :=
  ValidStateVec B ov nd.σ ∧ ∀ κ ∈ nd.β, κ.1 < B ∧ κ.2 < B

/-- Action of `φ` on a `CenterNode`. -/
def phiCenterNode (B : ℕ) (ov : List Bool) (nd : CenterNode) : CenterNode where
  σ := phiState B ov nd.σ
  β := nd.β.map (phiCol B)

/-- Single-phase full-column relation of the base-`B` carry automaton. -/
def fullColumn (B a r lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let s := lo + hi
  ([0, 1].filter (fun b => (s + b) / B == r)).map
    (fun b => ((s + a) % B, (s + a) / B, (s + b) % B, b))

/-- Multi-phase column transition of the base-`B` carry automaton. -/
def advanceAux (B : ℕ) : List Bool → List PhaseState → ℕ → ℕ →
    List (List PhaseState × (ℕ × ℕ))
  | [], [], lo, hi => [([], (lo, hi))]
  | o :: os, st :: sts, lo, hi =>
    (fullColumn B st.a st.r lo hi).flatMap (fun q =>
      let nxt := if o then st.p else q.2.2.1
      let st' : PhaseState := ⟨q.2.1, q.2.2.2, if o then q.2.2.1 else 0⟩
      (advanceAux B os sts q.1 nxt).map (fun res => (st' :: res.1, res.2)))
  | [], _ :: _, _, _ => []
  | _ :: _, [], _, _ => []

/-- Transition relation `(σ, β) → (σ', β')` by column `κ` in the center automaton. -/
def centerEdge (B : ℕ) (ov : List Bool) (nd : CenterNode) (κ : ℕ × ℕ) (nd' : CenterNode) : Prop :=
  κ.1 < B ∧ κ.2 < B ∧
  ∃ hd tl, nd.β = hd :: tl ∧ (nd'.σ, hd) ∈ advanceAux B ov nd.σ κ.1 κ.2 ∧ nd'.β = tl ++ [κ]

/-- Multi-step path in the center automaton reading column list `cols`. -/
inductive CenterPath (B : ℕ) (ov : List Bool) :
    CenterNode → List (ℕ × ℕ) → CenterNode → Prop
  | nil (nd : CenterNode) : CenterPath B ov nd [] nd
  | cons {nd₁ nd₂ nd₃ : CenterNode} {κ : ℕ × ℕ} {cols : List (ℕ × ℕ)} :
      centerEdge B ov nd₁ κ nd₂ →
      CenterPath B ov nd₂ cols nd₃ →
      CenterPath B ov nd₁ (κ :: cols) nd₃

/-! ### Six-Seed Forward Trajectories and Counting Finset (Corollary 3, Theorems 7–8, Corollary 9) -/

/-- Enumeration of the six root seeds `x(0), x(1), x(2), y(0), y(1), y(2)`. -/
def sixSeed : Fin 6 → ℕ
  | ⟨0, _⟩ => xFam 0
  | ⟨1, _⟩ => xFam 1
  | ⟨2, _⟩ => xFam 2
  | ⟨3, _⟩ => yFam 0
  | ⟨4, _⟩ => yFam 1
  | ⟨5, _⟩ => yFam 2

/-- Initial base-6 digit lengths of the six root seeds (`110, 112, 114, 108, 110, 112`). -/
def sixSeedBaseLen : Fin 6 → ℕ
  | ⟨0, _⟩ => 110
  | ⟨1, _⟩ => 112
  | ⟨2, _⟩ => 114
  | ⟨3, _⟩ => 108
  | ⟨4, _⟩ => 110
  | ⟨5, _⟩ => 112

/-- Unified six-seed forward-orbit parameterization `(s, t) ↦ revAdd6^[t] (sixSeed s)`. -/
def sixSeedMap (p : Fin 6 × ℕ) : ℕ :=
  revAdd6^[p.2] (sixSeed p.1)

/-- Exact step count `t` along a seed of initial digit length `L₀` whose iterates have at most `D`
base-6 digits (`< 6 ^ D`). -/
def seedCount (D L₀ : ℕ) : ℕ :=
  if L₀ ≤ D then 2 * (D + 1 - L₀) else 0

/-- Index set of `(seed, step)` pairs whose iterates have at most `D` base-6 digits (`< 6 ^ D`). -/
def orbitPairsFinset (D : ℕ) : Finset (Fin 6 × ℕ) :=
  Finset.univ.biUnion (fun s : Fin 6 =>
    (Finset.range (seedCount D (sixSeedBaseLen s))).map
      ⟨fun t => (s, t), fun _ _ h => (Prod.mk.inj h).2⟩)

/-- Constructive finite set of all six-seed trajectory iterates strictly below `6 ^ D`. -/
def familyOrbitsFinset (D : ℕ) : Finset ℕ :=
  (orbitPairsFinset D).image sixSeedMap

/-! ### Headline Theorems (v1/v2 Surface Preserved Unchanged) -/

/-- There are infinitely many base-6 Lychrel numbers. -/
theorem infinite_lychrel6 : Set.Infinite {n : ℕ | IsLychrel6 n} := by
  sorry

/-- Every member of Family 1 is a base-6 Lychrel number. -/
theorem xValue_lychrel : ∀ m : ℕ, IsLychrel6 (xValue m) := by
  sorry

/-- Family 1 satisfies the exact 12-step self-similar recurrence `T^[12](x(m)) = x(m + 3)`. -/
theorem xValue_step12 : ∀ m : ℕ, revAdd6^[12] (xValue m) = xValue (m + 3) := by
  sorry

/-- Family 1 is strictly increasing. -/
theorem xValue_strictMono : StrictMono xValue := by
  sorry

/-- Exact base-10 value of the smallest Family 1 member `x(0)` (86 decimal digits). -/
theorem xValue_zero_eq :
    xValue 0 =
      10597199767879923759424316990930862796672101123713351165673551415976972661719017382131 := by
  sorry

/-- Every member of Family 2 is a base-6 Lychrel number. -/
theorem yValue_lychrel : ∀ m : ℕ, IsLychrel6 (yValue m) := by
  sorry

/-- Family 2 satisfies the exact 12-step self-similar recurrence `T^[12](y(m)) = y(m + 3)`. -/
theorem yValue_step12 : ∀ m : ℕ, revAdd6^[12] (yValue m) = yValue (m + 3) := by
  sorry

/-- Family 2 is strictly increasing. -/
theorem yValue_strictMono : StrictMono yValue := by
  sorry

/-- Exact base-10 value of the smallest Family 2 member `y(0)` (84 decimal digits). -/
theorem yValue_zero_eq :
    yValue 0 =
      293400065643122906317218502532643307621072769521307830691373332756338351497087823275 := by
  sorry

/-- The two infinite families are pairwise disjoint (`x(m) ≠ y(n)` for all `m, n`). -/
theorem xValue_disjoint_yValue : ∀ m n : ℕ, xValue m ≠ yValue n := by
  sorry

/-! ### Complete Companion-Paper Main Results (All 9 of 10 Lean-Proved Main Results) -/

/-- **Theorem 1**: For every `m ≥ 0`, `revAdd6^[12] (xFam m) = xFam (m + 3)` and no iterate
`revAdd6^[t] (xFam m)` for `t < 12` is a base-6 palindrome. -/
theorem xFam_cycle_and_no_pal (m : ℕ) :
    revAdd6^[12] (xFam m) = xFam (m + 3) ∧
    ∀ t < 12, ¬ IsPalindrome6 (revAdd6^[t] (xFam m)) := by
  sorry

/-- **Theorem 2**: For every `m ≥ 0`, `revAdd6^[12] (yFam m) = yFam (m + 3)` and no iterate
`revAdd6^[t] (yFam m)` for `t < 12` is a base-6 palindrome. -/
theorem yFam_cycle_and_no_pal (m : ℕ) :
    revAdd6^[12] (yFam m) = yFam (m + 3) ∧
    ∀ t < 12, ¬ IsPalindrome6 (revAdd6^[t] (yFam m)) := by
  sorry

/-- **Corollary 3**: Every forward iterate `sixSeedMap (i, t) = revAdd6^[t] (sixSeed i)` across
the six seeds `x(0), x(1), x(2), y(0), y(1), y(2)` is positive (`≥ 1`) and base-6 Lychrel. -/
theorem sixSeedMap_pos_and_lychrel (p : Fin 6 × ℕ) :
    1 ≤ sixSeedMap p ∧ IsLychrel6 (sixSeedMap p) := by
  sorry

/-- **Lemma 4 (Lemma S)**: Symbolic two-run step soundness — for every valid two-run form `F`
and every `k ≥ 0` (with `k ≥ 1` on overflow), `revAdd6 (formVal F k)` equals `formVal` of the
symbolic successor form. -/
theorem stepForm_sound {F : Form} (hF : ValidForm F) (k : ℕ)
    (hk : (stepForm F).2 = true → 1 ≤ k) :
    revAdd6 (formVal F k) =
      formVal (stepForm F).1 (if (stepForm F).2 then k - 1 else k) := by
  sorry

/-- **Theorem 5 (Part 1)**: Across all 13 symbolic rows `0 ≤ t ≤ 12`, `stepFormN yForm0 t` has
base-6 complemented center block `compList6` and complemented run digits `h, l` relative to
`stepFormN xForm0 t`. -/
theorem stepFormN_xForm0_yForm0_duality {t : ℕ} (ht : t ≤ 12) :
    (stepFormN yForm0 t).1.M = compList6 (stepFormN xForm0 t).1.M ∧
    (stepFormN yForm0 t).1.h = compDigit6 (stepFormN xForm0 t).1.h ∧
    (stepFormN yForm0 t).1.l = compDigit6 (stepFormN xForm0 t).1.l := by
  sorry

/-- **Theorem 5 (Part 2)**: Across all 13 symbolic rows `0 ≤ t ≤ 12`, both `stepFormN xForm0 t`
and `stepFormN yForm0 t` accumulate the identical overflow count `t / 2`. -/
theorem stepFormN_xForm0_yForm0_overflows {t : ℕ} (ht : t ≤ 12) :
    (stepFormN xForm0 t).2 = t / 2 ∧ (stepFormN yForm0 t).2 = t / 2 := by
  sorry

/-- **Proposition 6**: For every base `B ≥ 2`, overflow schedule `ov`, valid center-automaton
nodes `nd, nd'`, and valid digit-pair column list `cols`, the complement involution `φ` preserves
valid paths bijectively. -/
theorem centerPath_phi {B : ℕ} (hB : 2 ≤ B) {ov : List Bool} {nd nd' : CenterNode}
    {cols : List (ℕ × ℕ)} (hnd : ValidCenterNode B ov nd) (hnd' : ValidCenterNode B ov nd')
    (hcols : ∀ κ ∈ cols, κ.1 < B ∧ κ.2 < B) :
    CenterPath B ov nd cols nd' ↔
      CenterPath B ov (phiCenterNode B ov nd) (cols.map (phiCol B)) (phiCenterNode B ov nd') := by
  sorry

/-- **Theorem 7**: The six-seed forward-orbit map `sixSeedMap : Fin 6 × ℕ → ℕ` is injective:
all forward iterates across `x(0), x(1), x(2), y(0), y(1), y(2)` are pairwise distinct. -/
theorem sixSeedMap_injective : Function.Injective sixSeedMap := by
  sorry

/-- **Theorem 8 (Part 1)**: Exact membership characterization — `familyOrbitsFinset D` consists
of precisely the forward iterates of the six seeds strictly below `6 ^ D`. -/
theorem mem_familyOrbitsFinset_iff {D n : ℕ} :
    n ∈ familyOrbitsFinset D ↔ n < 6 ^ D ∧ ∃ p : Fin 6 × ℕ, sixSeedMap p = n := by
  sorry

/-- **Theorem 8 (Part 2)**: For every integer `D ≥ 113`, the finite set `familyOrbitsFinset D` of
six-seed iterates strictly below `6 ^ D` has exact cardinality `12 * (D - 110)`. -/
theorem familyOrbitsFinset_card_of_ge {D : ℕ} (hD : 113 ≤ D) :
    (familyOrbitsFinset D).card = 12 * (D - 110) := by
  sorry

/-- **Corollary 9**: For every integer `D ≥ 113`, at least `12 * (D - 110)` natural numbers
strictly below `6 ^ D` are base-6 Lychrel numbers. -/
theorem lychrel6_ncard_lt_pow_ge {D : ℕ} (hD : 113 ≤ D) :
    12 * (D - 110) ≤ Set.ncard {n : ℕ | n < 6 ^ D ∧ IsLychrel6 n} := by
  sorry

end LychrelBase6
