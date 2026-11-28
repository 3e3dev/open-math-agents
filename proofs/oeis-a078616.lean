import OMAStatements.S_oeis_a078616
import Mathlib

open OMA.S_oeis_a078616 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078616.main) := by
  intro h
  have h0 := h 0
  have hp : ∀ p : Nat.Partition 0, p.parts.count 1 = 0 := by
    intro p
    apply Multiset.count_eq_zero.mpr
    intro hm
    have hle := Multiset.le_sum_of_mem hm
    rw [p.parts_sum] at hle
    omega
  have ho : onesOdd 0 = 0 := Finset.sum_eq_zero (fun p _ => hp p)
  have he : onesEven 0 = 0 := Finset.sum_eq_zero (fun p _ => hp p)
  rw [ho, he] at h0
  simp [a, A010815] at h0
