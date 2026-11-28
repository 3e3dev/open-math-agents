import OMAStatements.S_oeis_a206912
import Mathlib

/-!
# OEIS A206912: differences are 1 or 2

At most one harmonic sum lies in each interval [log(n+1), log(n+2)), because any
harmonic sum below log(n+2) has index at most n, and consecutive such sums differ by
more than 1/(n+1), which is at least log(n+2) - log(n+1).
-/

namespace OMA.A206912Proof

lemma harmonic_mono : Monotone (fun j : ℕ => (harmonic j : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro j
  have h : (0 : ℝ) ≤ ((j : ℝ) + 1)⁻¹ := by positivity
  simp only [harmonic_succ]
  push_cast
  linarith

lemma idx_le (n j : ℕ) (h : (harmonic j : ℝ) < Real.log ((n : ℝ) + 1 + 1)) : j ≤ n := by
  by_contra hc
  rw [not_le] at hc
  have h1 := log_add_one_le_harmonic j
  have h2 : Real.log ((n : ℝ) + 1 + 1) ≤ Real.log ((j + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    have : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hc
    push_cast
    linarith
  linarith

lemma log_step (n : ℕ) :
    Real.log ((n : ℝ) + 1 + 1) ≤ Real.log ((n : ℝ) + 1) + ((n : ℝ) + 1)⁻¹ := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by positivity
  have h := Real.log_le_sub_one_of_pos hq
  rw [Real.log_div (by positivity) (by positivity)] at h
  have e : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = ((n : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [e] at h
  linarith

lemma no_two (n i j : ℕ) (hij : i < j)
    (hi : Real.log ((n : ℝ) + 1) ≤ (harmonic i : ℝ))
    (hj : (harmonic j : ℝ) < Real.log ((n : ℝ) + 1 + 1)) : False := by
  have hjn := idx_le n j hj
  have hm : (harmonic (i + 1) : ℝ) ≤ (harmonic j : ℝ) := harmonic_mono (by omega)
  have hs : (harmonic (i + 1) : ℝ) = (harmonic i : ℝ) + ((i : ℝ) + 1)⁻¹ := by
    rw [harmonic_succ]
    push_cast
    ring
  have hlt : ((n : ℝ) + 1)⁻¹ < ((i : ℝ) + 1)⁻¹ := by
    apply inv_strictAnti₀ (by positivity)
    have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show i + 1 ≤ n by omega)
    linarith
  have := log_step n
  linarith

end OMA.A206912Proof

open OMA.A206912Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a206912.main := by
  intro n _
  have hfin : ({j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log (((n + 1 : ℕ) : ℝ) + 1)}).Finite := by
    apply Set.Finite.subset (Set.finite_Iic n)
    rintro j ⟨_, hj⟩
    push_cast at hj
    exact idx_le n j hj
  have hsub : {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log ((n : ℝ) + 1)} ⊆
      {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log (((n + 1 : ℕ) : ℝ) + 1)} := by
    rintro j ⟨h1, hj⟩
    refine ⟨h1, lt_of_lt_of_le hj ?_⟩
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  have hone : ({j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log (((n + 1 : ℕ) : ℝ) + 1)} \
      {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log ((n : ℝ) + 1)}).ncard ≤ 1 := by
    rw [Set.ncard_le_one (hfin.subset Set.sdiff_subset)]
    rintro i ⟨⟨hi1, hi2⟩, hi3⟩ j ⟨⟨hj1, hj2⟩, hj3⟩
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hi3 hj3
    push_cast at hi2 hj2
    have hi4 := hi3 hi1
    have hj4 := hj3 hj1
    rcases lt_trichotomy i j with h | h | h
    · exact (no_two n i j h hi4 hj2).elim
    · exact h
    · exact (no_two n j i h hj4 hi2).elim
  unfold OMA.S_oeis_a206912.a
  omega
