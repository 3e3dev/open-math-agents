import OMAStatements.S_oeis_a066337
import Mathlib

/-!
# OEIS A066337: recurrence and generating function

The low part takes each value in the range from -1 to 10, so `a n` has a closed form in
terms of `n / 16` and `n % 16` (with value -1 on the residues 11, 12, 13, 14). The
recurrence is then checked residue by residue, and the generating function identity is
the same recurrence coefficientwise together with the first 29 coefficients.
-/

namespace OMA.A066337

open OMA.S_oeis_a066337

theorem low_tab (r : ℕ) (hr : r < 16) :
    (r = 0 ∧ low r = 0) ∨
    (r = 1 ∧ low r = -1) ∨
    (r = 2 ∧ low r = 1) ∨
    (r = 3 ∧ low r = 0) ∨
    (r = 4 ∧ low r = 3) ∨
    (r = 5 ∧ low r = 2) ∨
    (r = 6 ∧ low r = 4) ∨
    (r = 7 ∧ low r = 3) ∨
    (r = 8 ∧ low r = 6) ∨
    (r = 9 ∧ low r = 5) ∨
    (r = 10 ∧ low r = 7) ∨
    (r = 11 ∧ low r = 6) ∨
    (r = 12 ∧ low r = 9) ∨
    (r = 13 ∧ low r = 8) ∨
    (r = 14 ∧ low r = 10) ∨
    (r = 15 ∧ low r = 9) := by
  interval_cases r <;> simp [low]

def g (s : ℕ) : ℕ :=
  if s = 0 then 0 else if s = 1 then 2 else if s = 2 then 5 else if s = 3 then 4 else if s = 4 then 6 else if s = 5 then 9 else if s = 6 then 8 else if s = 7 then 10 else if s = 8 then 13 else if s = 9 then 12 else if s = 10 then 14 else if s = 15 then 17 else 0

theorem g_tab (s : ℕ) (hs : s < 16) :
    (s = 0 ∧ g s = 0) ∨
    (s = 1 ∧ g s = 2) ∨
    (s = 2 ∧ g s = 5) ∨
    (s = 3 ∧ g s = 4) ∨
    (s = 4 ∧ g s = 6) ∨
    (s = 5 ∧ g s = 9) ∨
    (s = 6 ∧ g s = 8) ∨
    (s = 7 ∧ g s = 10) ∨
    (s = 8 ∧ g s = 13) ∨
    (s = 9 ∧ g s = 12) ∨
    (s = 10 ∧ g s = 14) ∨
    (s = 15 ∧ g s = 17) ∨ (11 ≤ s ∧ s ≤ 14) := by
  interval_cases s <;> simp [g]

theorem a_closed (n : ℕ) :
    a n = if 11 ≤ n % 16 ∧ n % 16 ≤ 14 then -1 else ((16 * (n / 16) + g (n % 16) : ℕ) : ℤ) := by
  have hg := g_tab (n % 16) (Nat.mod_lt _ (by norm_num))
  split_ifs with hc
  · unfold a
    rw [dif_neg]
    rintro ⟨m, hm⟩
    have hl := low_tab (m % 16) (Nat.mod_lt _ (by norm_num))
    unfold value at hm
    omega
  · have key : ∀ m : ℕ, value m = (n : ℤ) → 16 * (n / 16) + g (n % 16) ≤ m := by
      intro m hm
      have hl := low_tab (m % 16) (Nat.mod_lt _ (by norm_num))
      unfold value at hm
      omega
    have hval : value (16 * (n / 16) + g (n % 16)) = (n : ℤ) := by
      have hl := low_tab ((16 * (n / 16) + g (n % 16)) % 16) (Nat.mod_lt _ (by norm_num))
      unfold value
      omega
    have h : ∃ m : ℕ, value m = (n : ℤ) := ⟨_, hval⟩
    unfold a
    rw [dif_pos h]
    have hf : Nat.find h = 16 * (n / 16) + g (n % 16) :=
      le_antisymm (Nat.find_min' h hval) (key _ (Nat.find_spec h))
    rw [hf]

theorem a_shift (q j : ℕ) :
    a (16 * q + j) = if 11 ≤ j % 16 ∧ j % 16 ≤ 14 then -1
      else ((16 * (q + j / 16) + g (j % 16) : ℕ) : ℤ) := by
  rw [a_closed, Nat.mul_add_mod, Nat.mul_add_div (by norm_num)]

theorem a_shift0 (q : ℕ) : a (16 * q) = ((16 * q : ℕ) : ℤ) := by
  have := a_shift q 0
  simpa [g] using this

theorem rec_aux (q r : ℕ) (hr : r < 16) :
    a (16 * q + r + 29) = a ((16 * q + r) + 28) - a ((16 * q + r) + 25) + a ((16 * q + r) + 24) - a ((16 * q + r) + 21) + a ((16 * q + r) + 20) - a ((16 * q + r) + 17) + a ((16 * q + r) + 16) + a ((16 * q + r) + 13) - a ((16 * q + r) + 12) + a ((16 * q + r) + 9) - a ((16 * q + r) + 8) + a ((16 * q + r) + 5) - a ((16 * q + r) + 4) + a ((16 * q + r) + 1) - a ((16 * q + r)) := by
  interval_cases r <;>
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, a_shift, a_shift0] <;>
    norm_num [g] <;> ring

theorem rec_shift (m : ℕ) :
    a (m + 29) = a (m + 28) - a (m + 25) + a (m + 24) - a (m + 21) + a (m + 20) - a (m + 17) + a (m + 16) + a (m + 13) - a (m + 12) + a (m + 9) - a (m + 8) + a (m + 5) - a (m + 4) + a (m + 1) - a m := by
  have h := rec_aux (m / 16) (m % 16) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at h
  exact h

open PowerSeries

theorem den_eq : denominator = 1 - X ^ 1 + X ^ 4 - X ^ 5 + X ^ 8 - X ^ 9 + X ^ 12 - X ^ 13 - X ^ 16 + X ^ 17 - X ^ 20 + X ^ 21 - X ^ 24 + X ^ 25 - X ^ 28 + X ^ 29 := by
  unfold denominator
  ring

theorem num_eq : numerator = C (2) * X ^ 1 + C (3) * X ^ 2 + C (-1) * X ^ 3 + C (2) * X ^ 4 + C (5) * X ^ 5 + C (2) * X ^ 6 + C (1) * X ^ 7 + C (5) * X ^ 8 + C (4) * X ^ 9 + C (4) * X ^ 10 + C (-14) * X ^ 11 + C (5) * X ^ 12 + C (4) * X ^ 13 + C (4) * X ^ 14 + C (4) * X ^ 15 + C (4) * X ^ 16 + C (2) * X ^ 17 + C (1) * X ^ 18 + C (5) * X ^ 19 + C (2) * X ^ 20 + C (-1) * X ^ 21 + C (2) * X ^ 22 + C (3) * X ^ 23 + C (-1) * X ^ 24 + C (2) * X ^ 27 + C (-1) * X ^ 28 := by
  unfold numerator
  simp only [map_neg, map_ofNat, map_one]
  ring

end OMA.A066337

open OMA.S_oeis_a066337 OMA.A066337 in
theorem OMA.solution : type_of% @OMA.S_oeis_a066337.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 29 := ⟨n - 29, by omega⟩
    exact rec_shift m
  · unfold generatingFunction
    rw [den_eq, num_eq]
    ext n
    simp only [sub_mul, add_mul, one_mul, map_add, map_sub, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 29 with hn | hn
    · interval_cases n <;> simp [a_closed, g]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 29 := ⟨n - 29, by omega⟩
      have h := rec_shift m
      simp
      linarith
