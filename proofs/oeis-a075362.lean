import OMAStatements.S_oeis_a075362
import Mathlib

/-!
# OEIS A075362: antidiagonal sums of the triangle of multiples equal A023855

The antidiagonal sum is `Sum_{k < j} (m - k) * k` with `j = m / 2 + 1`, and
`6 * Sum_{k < j} (m - k) * k + 2 j^3 + j + 3 m j = 3 m j^2 + 3 j^2` for `j <= m + 1`.
-/

open Finset OMA.S_oeis_a075362

theorem OMA.sumClosed (m : ℕ) : ∀ j : ℕ, j ≤ m + 1 →
    6 * (∑ k ∈ range j, (m - k) * k) + 2 * j ^ 3 + j + 3 * m * j
      = 3 * m * j ^ 2 + 3 * j ^ 2 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
    rw [Finset.sum_range_succ]
    have e : j + d - j = d := by omega
    rw [e]
    nlinarith [h]

theorem OMA.antidiagEq (m j : ℕ) (hjm : j ≤ m) (h1 : m < 2 * j) (h2 : 2 * j ≤ m + 2) :
    antidiag m = ∑ k ∈ range j, (m - k) * k := by
  unfold antidiag tri
  have hsub : range j ⊆ range m := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [if_pos (by omega)]
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    rw [if_neg (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a075362.main := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have ht : 1 ≤ t := by omega
    rw [OMA.antidiagEq (2 * t + 1) (t + 1) (by omega) (by omega) (by omega)]
    have h := OMA.sumClosed (2 * t + 1) (t + 1) (by omega)
    unfold a023855
    rw [if_neg (by omega)]
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    nlinarith [h]
  · rw [OMA.antidiagEq (2 * t + 1 + 1) (t + 2) (by omega) (by omega) (by omega)]
    have h := OMA.sumClosed (2 * t + 1 + 1) (t + 2) (by omega)
    unfold a023855
    rw [if_pos (by omega)]
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    nlinarith [h]
