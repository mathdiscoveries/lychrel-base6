/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LychrelBase6

/-!
# Base-6 Lychrel Numbers: Proved Solution (`Solution`)

Discharges every theorem of `Challenge.lean` — all 10 backward-compatible v1/v2 statements
plus all 9 Lean-proved main results of the companion paper — from the unconditional
carry-automaton formalization in `LychrelBase6`, using only Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace LychrelBase6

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

private theorem xValue_eq_xFam (m : ℕ) : xValue m = xFam m := rfl

private theorem yValue_eq_yFam (m : ℕ) : yValue m = yFam m := rfl

theorem xValue_lychrel : ∀ m : ℕ, IsLychrel6 (xValue m) :=
  xFam_lychrel

theorem xValue_step12 : ∀ m : ℕ, revAdd6^[12] (xValue m) = xValue (m + 3) :=
  xFam_step12

theorem xValue_strictMono : StrictMono xValue :=
  xFam_strictMono

theorem xValue_zero_eq :
    xValue 0 =
      10597199767879923759424316990930862796672101123713351165673551415976972661719017382131 :=
  xFam_zero_eq

theorem yValue_lychrel : ∀ m : ℕ, IsLychrel6 (yValue m) :=
  yFam_lychrel

theorem yValue_step12 : ∀ m : ℕ, revAdd6^[12] (yValue m) = yValue (m + 3) :=
  yFam_step12

theorem yValue_strictMono : StrictMono yValue :=
  yFam_strictMono

theorem yValue_zero_eq :
    yValue 0 =
      293400065643122906317218502532643307621072769521307830691373332756338351497087823275 :=
  yFam_zero_eq

theorem xValue_disjoint_yValue : ∀ m n : ℕ, xValue m ≠ yValue n :=
  xFam_disjoint_yFam

theorem stepFormN_xForm0_yForm0_overflows {t : ℕ} (ht : t ≤ 12) :
    (stepFormN xForm0 t).2 = t / 2 ∧ (stepFormN yForm0 t).2 = t / 2 :=
  ⟨(stepFormN_xForm0_eq ht).2, (stepFormN_yForm0_eq ht).2⟩

theorem mem_familyOrbitsFinset_iff {D n : ℕ} :
    n ∈ familyOrbitsFinset D ↔ n < 6 ^ D ∧ ∃ p : Fin 6 × ℕ, sixSeedMap p = n := by
  constructor
  · intro hn
    have hp := mem_familyOrbitsFinset_properties hn
    rcases Finset.mem_image.mp hn with ⟨p, _, hp_eq⟩
    exact ⟨hp.2.1, ⟨p, hp_eq⟩⟩
  · rintro ⟨hlt, ⟨s, t⟩, rfl⟩
    have hlow : 6 ^ (sixSeedBaseLen s + t / 2 - 1) ≤ sixSeedMap (s, t) := by
      match s with
      | ⟨0, _⟩ =>
          simpa [sixSeedMap, sixSeed, sixSeedBaseLen, Nat.add_sub_assoc (by omega : 1 ≤ 110)] using
            (iterate_xFam_pow_bounds 0 t).1
      | ⟨1, _⟩ =>
          simpa [sixSeedMap, sixSeed, sixSeedBaseLen, Nat.add_sub_assoc (by omega : 1 ≤ 112)] using
            (iterate_xFam_pow_bounds 1 t).1
      | ⟨2, _⟩ =>
          simpa [sixSeedMap, sixSeed, sixSeedBaseLen, Nat.add_sub_assoc (by omega : 1 ≤ 114)] using
            (iterate_xFam_pow_bounds 2 t).1
      | ⟨3, _⟩ =>
          simpa [sixSeedMap, sixSeed, sixSeedBaseLen, Nat.add_sub_assoc (by omega : 1 ≤ 108)] using
            (iterate_yFam_pow_bounds 0 t).1
      | ⟨4, _⟩ =>
          simpa [sixSeedMap, sixSeed, sixSeedBaseLen, Nat.add_sub_assoc (by omega : 1 ≤ 110)] using
            (iterate_yFam_pow_bounds 1 t).1
      | ⟨5, _⟩ =>
          simpa [sixSeedMap, sixSeed, sixSeedBaseLen, Nat.add_sub_assoc (by omega : 1 ≤ 112)] using
            (iterate_yFam_pow_bounds 2 t).1
    have hlt_pow : 6 ^ (sixSeedBaseLen s + t / 2 - 1) < 6 ^ D := lt_of_le_of_lt hlow hlt
    have hexp_lt : sixSeedBaseLen s + t / 2 - 1 < D :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 6)).mp hlt_pow
    have hbase : 108 ≤ sixSeedBaseLen s := by
      match s with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => simp [sixSeedBaseLen]
    have ht : t < seedCount D (sixSeedBaseLen s) := by
      have hle : sixSeedBaseLen s ≤ D := by omega
      simp [seedCount, hle]
      omega
    refine Finset.mem_image.mpr ⟨(s, t), ?_, rfl⟩
    simp only [orbitPairsFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_range]
    exact ⟨s, t, ht, rfl⟩

end LychrelBase6
