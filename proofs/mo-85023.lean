import OMAStatements.S_mo_85023
import Mathlib

/-!
# MathOverflow 85023: the alleged Kummer bound fails

Counterexample: `n = 1`, `b = 3/2`, `x = 0`. The Kummer sum equals `1`, while
`Γ(3/2) = √π / 2 < 1` because `π < 4`.
-/

open OMA.S_mo_85023 in
theorem OMA.solution : type_of% @OMA.S_mo_85023.main := by
  intro h
  have h1 := h 1 (3 / 2) 0 one_pos (by norm_num)
  have hk : kummerNeg 1 (3 / 2) 0 = 1 := by
    simp [kummerNeg, Finset.sum_range_succ]
  have hG : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    have e : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hs : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_four]
  rw [hk, hG] at h1
  simp at h1
  linarith
