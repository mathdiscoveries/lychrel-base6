/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Common

/-!
# Definition Sanity Tests and Hypothesis-Satisfiability Witnesses for `LychrelBase6`

Pure-kernel positive and negative definition checks for every definition in
`Challenge.lean`, plus hypothesis-satisfiability witnesses for every quantified theorem in
`Challenge.lean`. Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

set_option maxRecDepth 4096

namespace LychrelBase6Sanity

open LychrelBase6

def sampleForm : Form := ⟨[1], 5, [0], 0, [1]⟩

/-! ## Core reverse-and-add definitions -/

theorem rev6_pos : rev6 13 = 8 := by decide
theorem rev6_neg : rev6 13 ≠ 13 := by decide

theorem revAdd6_pos : revAdd6 13 = 21 := by decide
theorem revAdd6_neg : revAdd6 13 ≠ 13 := by decide

theorem isPalindrome6_pos : IsPalindrome6 7 := by unfold IsPalindrome6; decide
theorem isPalindrome6_neg : ¬ IsPalindrome6 13 := by unfold IsPalindrome6; decide

theorem isLychrel6_pos (n : ℕ) (h : IsLychrel6 n) : IsLychrel6 (revAdd6 n) := by
  intro j
  have hj := h (j + 1)
  rwa [Function.iterate_succ_apply] at hj
theorem isLychrel6_neg : ¬ IsLychrel6 7 := by
  intro h
  exact h 0 isPalindrome6_pos

theorem ofDigits6MSB_pos : ofDigits6MSB [2, 1] = 13 := rfl
theorem ofDigits6MSB_neg : ofDigits6MSB [2, 1] ≠ 0 := by decide

theorem addLSB6Aux_pos : addLSB6Aux [1, 2] [2, 1] 0 = ([3, 3], 0) := rfl
theorem addLSB6Aux_neg : addLSB6Aux [1, 2] [2, 1] 0 ≠ ([], 0) := by decide

/-! ## Two-run carry templates and symbolic step engine -/

theorem evalForm_pos : evalForm sampleForm 1 = [1, 5, 0, 0, 1] := rfl
theorem evalForm_neg : evalForm sampleForm 1 ≠ [] := by decide

theorem formVal_pos : formVal sampleForm 0 = 37 := rfl
theorem formVal_neg : formVal sampleForm 0 ≠ 0 := by decide

theorem validForm_pos : ValidForm sampleForm := by
  refine ⟨rfl, by decide, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩
  · intro d hd; simp [sampleForm] at hd; omega
  · intro d hd; simp [sampleForm] at hd; omega
  · intro d hd; simp [sampleForm] at hd; omega

theorem validForm_neg : ¬ ValidForm ⟨[], 5, [], 0, []⟩ := by
  rintro ⟨-, hne, -⟩
  exact hne rfl

theorem finishStepForm_pos :
    finishStepForm [1] [0] [1] 5 0 0 = (sampleForm, false) := rfl
theorem finishStepForm_neg :
    finishStepForm [1] [0] [1] 5 0 0 ≠ (sampleForm, true) := by decide

theorem stepForm_pos : (stepForm sampleForm).2 = false := rfl
theorem stepForm_neg : (stepForm sampleForm).2 ≠ true := by decide

theorem stepFormN_pos : (stepFormN sampleForm 0).1 = sampleForm := rfl
theorem stepFormN_neg : (stepFormN sampleForm 0).2 ≠ 1 := by decide

/-! ## Explicit families `x(m)` and `y(m)` -/

theorem xForm0_pos : xForm0.h = 5 := rfl
theorem xForm0_neg : xForm0.h ≠ 0 := by decide

theorem xFam_pos : xFam 0 = xValue 0 := rfl
theorem xFam_neg : xFam 0 ≠ 0 := by decide

theorem yForm0_pos : yForm0.h = 0 := rfl
theorem yForm0_neg : yForm0.h ≠ 5 := by decide

theorem yFam_pos : yFam 0 = yValue 0 := rfl
theorem yFam_neg : yFam 0 ≠ 0 := by decide

theorem xDigits_pos : (xDigits 0).length = 110 := by decide
theorem xDigits_neg : (xDigits 0).length ≠ 0 := by decide

theorem xValue_pos :
    xValue 0 = 10597199767879923759424316990930862796672101123713351165673551415976972661719017382131 := by
  decide
theorem xValue_neg : xValue 0 ≠ 0 := by decide

theorem yDigits_pos : (yDigits 0).length = 108 := by decide
theorem yDigits_neg : (yDigits 0).length ≠ 0 := by decide

theorem yValue_pos :
    yValue 0 = 293400065643122906317218502532643307621072769521307830691373332756338351497087823275 := by
  decide
theorem yValue_neg : yValue 0 ≠ 0 := by decide

/-! ## Complement duality and general base-`B` center automaton -/

theorem compDigit6_pos : compDigit6 2 = 3 := rfl
theorem compDigit6_neg : compDigit6 2 ≠ 2 := by decide

theorem compList6_pos : compList6 [1, 5] = [4, 0] := rfl
theorem compList6_neg : compList6 [1, 5] ≠ [] := by decide

theorem validPhaseState_pos : ValidPhaseState 6 false ⟨0, 0, 0⟩ := by unfold ValidPhaseState; decide
theorem validPhaseState_neg : ¬ ValidPhaseState 6 false ⟨2, 0, 0⟩ := by unfold ValidPhaseState; decide

theorem phiPhase_pos : phiPhase 6 false ⟨0, 0, 0⟩ = ⟨1, 1, 0⟩ := rfl
theorem phiPhase_neg : phiPhase 6 false ⟨0, 0, 0⟩ ≠ ⟨0, 0, 0⟩ := by decide

theorem phiState_pos : phiState 6 [false] [⟨0, 0, 0⟩] = [⟨1, 1, 0⟩] := rfl
theorem phiState_neg : phiState 6 [false] [⟨0, 0, 0⟩] ≠ [] := by decide

theorem phiCol_pos : phiCol 6 (1, 2) = (4, 3) := rfl
theorem phiCol_neg : phiCol 6 (1, 2) ≠ (1, 2) := by decide

theorem validStateVec_pos : ValidStateVec 6 [] [] := List.Forall₂.nil
theorem validStateVec_neg : ¬ ValidStateVec 6 [false] [] := by
  intro h; cases h

theorem validCenterNode_pos : ValidCenterNode 6 [] ⟨[], []⟩ :=
  ⟨List.Forall₂.nil, fun _ hκ => nomatch hκ⟩
theorem validCenterNode_neg : ¬ ValidCenterNode 6 [false] ⟨[], []⟩ := by
  intro h; cases h.1

theorem phiCenterNode_pos :
    phiCenterNode 6 [] ⟨[], [(1, 2)]⟩ = ⟨[], [(4, 3)]⟩ := rfl
theorem phiCenterNode_neg :
    phiCenterNode 6 [] ⟨[], [(1, 2)]⟩ ≠ ⟨[], []⟩ := by decide

theorem fullColumn_pos : fullColumn 6 0 0 1 1 = [(2, 0, 2, 0), (2, 0, 3, 1)] := rfl
theorem fullColumn_neg : fullColumn 6 0 0 1 1 ≠ [] := by decide

theorem advanceAux_pos : advanceAux 6 [] [] 1 2 = [([], (1, 2))] := rfl
theorem advanceAux_neg : advanceAux 6 [] [] 1 2 ≠ [] := by decide

theorem centerEdge_pos :
    centerEdge 6 [] ⟨[], [(1, 2)]⟩ (1, 2) ⟨[], [(1, 2)]⟩ := by
  refine ⟨by decide, by decide, ?_, rfl⟩
  simp [advanceAux]

theorem centerEdge_zeroDelay_pos :
    centerEdge 6 [false] ⟨[⟨0, 1, 0⟩], []⟩ (5, 0) ⟨[⟨0, 1, 0⟩], []⟩ := by
  refine ⟨by decide, by decide, ?_, rfl⟩
  decide

theorem centerEdge_neg :
    ¬ centerEdge 6 [false] ⟨[⟨0, 1, 0⟩], []⟩ (0, 0) ⟨[⟨0, 1, 0⟩], []⟩ := by
  rintro ⟨-, -, hadv, -⟩
  have hnil : advanceAux 6 [false] [⟨0, 1, 0⟩] 0 0 = [] := by decide
  rw [hnil] at hadv
  exact List.not_mem_nil hadv

theorem centerPath_pos : CenterPath 6 [] ⟨[], []⟩ [] ⟨[], []⟩ :=
  CenterPath.nil ⟨[], []⟩

theorem centerPath_zeroDelay_phi_witness :
    let nd : CenterNode := ⟨[⟨0, 1, 0⟩], []⟩
    CenterPath 6 [false] nd [(5, 0)] nd ∧
    CenterPath 6 [false] (phiCenterNode 6 [false] nd)
      ([(5, 0)].map (phiCol 6)) (phiCenterNode 6 [false] nd) := by
  constructor
  · exact CenterPath.cons centerEdge_zeroDelay_pos (CenterPath.nil _)
  · refine CenterPath.cons ⟨by decide, by decide, ?_, rfl⟩ (CenterPath.nil _)
    decide

theorem centerPath_neg :
    ¬ CenterPath 6 [false] ⟨[⟨0, 1, 0⟩], []⟩ [(0, 0)] ⟨[⟨0, 1, 0⟩], []⟩ := by
  intro h
  cases h with
  | cons he hrest =>
    cases hrest
    exact centerEdge_neg he

/-! ## Six-seed trajectories and counting finsets -/

theorem sixSeed_pos : sixSeed ⟨0, by decide⟩ = xFam 0 := rfl
theorem sixSeed_neg : sixSeed ⟨0, by decide⟩ ≠ 0 := xFam_neg

theorem sixSeedBaseLen_pos : sixSeedBaseLen ⟨0, by decide⟩ = 110 := rfl
theorem sixSeedBaseLen_neg : sixSeedBaseLen ⟨0, by decide⟩ ≠ 0 := by decide

theorem sixSeedMap_pos : sixSeedMap (⟨0, by decide⟩, 0) = xFam 0 := rfl
theorem sixSeedMap_neg : sixSeedMap (⟨0, by decide⟩, 0) ≠ 0 := xFam_neg

theorem seedCount_pos : seedCount 113 110 = 8 := rfl
theorem seedCount_neg : seedCount 100 110 ≠ 8 := by decide

theorem orbitPairsFinset_pos : (⟨0, by decide⟩, 0) ∈ orbitPairsFinset 113 := by decide
theorem orbitPairsFinset_neg : (⟨0, by decide⟩, 0) ∉ orbitPairsFinset 0 := by decide

theorem familyOrbitsFinset_pos : xFam 0 ∈ familyOrbitsFinset 113 :=
  Finset.mem_image.mpr ⟨(⟨0, by decide⟩, 0), orbitPairsFinset_pos, rfl⟩

theorem familyOrbitsFinset_neg : 0 ∉ familyOrbitsFinset 0 := by
  intro h
  rcases Finset.mem_image.mp h with ⟨p, hp, -⟩
  have hempty : orbitPairsFinset 0 = ∅ := by decide
  rw [hempty] at hp
  exact Finset.notMem_empty p hp

/-! ## Hypothesis-satisfiability witnesses for every quantified theorem in `Challenge.lean` -/

theorem nonvac_nat : ∃ (_ : ℕ), True := ⟨0, trivial⟩

theorem nonvac_two_nat : ∃ (_ _ : ℕ), True := ⟨0, 0, trivial⟩

theorem nonvac_seed_pair : ∃ (_ : Fin 6 × ℕ), True := ⟨(⟨0, by decide⟩, 0), trivial⟩

theorem nonvac_stepForm_sound :
    ∃ (F : Form) (_ : ValidForm F) (k : ℕ) (_ : (stepForm F).2 = true → 1 ≤ k), True :=
  ⟨sampleForm, validForm_pos, 1, fun _ => le_rfl, trivial⟩

theorem nonvac_le_12 : ∃ (t : ℕ) (_ : t ≤ 12), True := ⟨0, by decide, trivial⟩

theorem nonvac_centerPath_phi :
    ∃ (B : ℕ) (_ : 2 ≤ B) (ov : List Bool) (nd nd' : CenterNode)
      (cols : List (ℕ × ℕ)) (_ : ValidCenterNode B ov nd)
      (_ : ValidCenterNode B ov nd') (_ : ∀ κ ∈ cols, κ.1 < B ∧ κ.2 < B), True :=
  ⟨6, by decide, [false], ⟨[⟨0, 1, 0⟩], []⟩, ⟨[⟨0, 1, 0⟩], []⟩, [(5, 0)],
    ⟨List.Forall₂.cons (by unfold ValidPhaseState; decide) List.Forall₂.nil,
      fun _ h => nomatch h⟩,
    ⟨List.Forall₂.cons (by unfold ValidPhaseState; decide) List.Forall₂.nil,
      fun _ h => nomatch h⟩,
    by intro κ hκ; simp at hκ; subst hκ; decide, trivial⟩

theorem nonvac_ge_113 : ∃ (D : ℕ) (_ : 113 ≤ D), True := ⟨113, le_rfl, trivial⟩

end LychrelBase6Sanity
