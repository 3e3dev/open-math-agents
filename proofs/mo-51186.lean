import OMAStatements.S_mo_51186
import Mathlib

/-!
# MathOverflow 51186: the q-analogue of the positivity criterion fails

Counterexample: `a 0 = X`, `a 1 = 1 - X + X^2`, `a n = 0` otherwise.
-/

open Polynomial OMA.S_mo_51186

namespace OMA.P_mo_51186

/-- The counterexample sequence. -/
noncomputable def a : ℕ → ℝ[X]
  | 0 => X
  | 1 => 1 - X + X ^ 2
  | _ + 2 => 0

theorem gauss_zero (m : ℕ) : gauss m 0 = 1 := by
  cases m <;> simp [gauss]

theorem gauss_one_succ (m : ℕ) : gauss (m + 1) 1 = 1 + X * gauss m 1 := by
  rw [gauss, gauss_zero]; ring

theorem cn_add {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) : CoeffNonneg (p + q) := by
  intro k; rw [coeff_add]; exact add_nonneg (hp k) (hq k)

theorem cn_mul {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) : CoeffNonneg (p * q) := by
  intro k; rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem cn_X : CoeffNonneg (X : ℝ[X]) := by
  intro k; rw [coeff_X]; split_ifs <;> norm_num

theorem cn_one : CoeffNonneg (1 : ℝ[X]) := by
  intro k; rw [coeff_one]; split_ifs <;> norm_num

theorem cn_gauss_one (m : ℕ) : CoeffNonneg (gauss m 1) := by
  induction m with
  | zero => intro k; simp [gauss]
  | succ m ih => rw [gauss_one_succ]; exact cn_add cn_one (cn_mul cn_X ih)

theorem c_coeff_zero : ((1 : ℝ[X]) - X + X ^ 2).coeff 0 = 1 := by
  simp [coeff_one, coeff_X, coeff_X_pow]

theorem c_coeff_one : ((1 : ℝ[X]) - X + X ^ 2).coeff 1 = -1 := by
  simp [coeff_one, coeff_X, coeff_X_pow]

theorem c_coeff_ge (k : ℕ) : 0 ≤ ((1 : ℝ[X]) - X + X ^ 2).coeff (k + 2) := by
  simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  split_ifs <;> first | omega | norm_num

theorem h_step (m : ℕ) : ((1 : ℝ[X]) - X + X ^ 2) * gauss (m + 1) 1
    = (1 - X + X ^ 2) + X * ((1 - X + X ^ 2) * gauss m 1) := by
  rw [gauss_one_succ]; ring

theorem h_good (m : ℕ) : CoeffNonneg (((1 : ℝ[X]) - X + X ^ 2) * gauss (m + 2) 1) ∧
    (((1 : ℝ[X]) - X + X ^ 2) * gauss (m + 2) 1).coeff 0 = 1 := by
  induction m with
  | zero =>
    have e : ((1 : ℝ[X]) - X + X ^ 2) * gauss 2 1 = 1 + X ^ 3 := by
      rw [gauss_one_succ, gauss_one_succ]
      simp only [gauss]
      simp
      ring
    rw [e]
    constructor
    · intro k
      simp only [coeff_add, coeff_one, coeff_X_pow]
      split_ifs <;> norm_num
    · simp [coeff_one, coeff_X_pow]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [h_step (m + 2)]
    constructor
    · intro k
      rcases k with _ | _ | k
      · rw [coeff_add, coeff_X_mul_zero, c_coeff_zero]; norm_num
      · rw [coeff_add, coeff_X_mul, c_coeff_one, h2]; norm_num
      · rw [coeff_add, coeff_X_mul]
        exact add_nonneg (c_coeff_ge k) (h1 _)
    · rw [coeff_add, coeff_X_mul_zero, c_coeff_zero]; norm_num

theorem T_zero_left (j : ℕ) : T a 0 j = X := by
  simp [T, a, gauss_zero]

theorem T_zero_right (i : ℕ) : T a i 0 = X := by
  simp [T, a, gauss_zero]

theorem T_succ (i j : ℕ) : T a (i + 1) (j + 1)
    = X + (1 - X + X ^ 2) * gauss (i + 1) 1 * gauss (j + 1) 1 := by
  unfold T
  have hm : min (i + 1) (j + 1) + 1 = min i j + 1 + 1 := by omega
  rw [hm, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [a, gauss_zero]
  ring

theorem cn_T (i j : ℕ) : CoeffNonneg (T a i j) := by
  rcases i with _ | i
  · rw [T_zero_left]; exact cn_X
  rcases j with _ | j
  · rw [T_zero_right]; exact cn_X
  rw [T_succ]
  rcases i with _ | i
  · rcases j with _ | j
    · have e : (X : ℝ[X]) + (1 - X + X ^ 2) * gauss (0 + 1) 1 * gauss (0 + 1) 1 = 1 + X ^ 2 := by
        rw [gauss_one_succ]
        simp only [gauss]
        simp
        ring
      rw [e]
      intro k
      simp only [coeff_add, coeff_one, coeff_X_pow]
      split_ifs <;> norm_num
    · have e : gauss (0 + 1) 1 = 1 := by
        rw [gauss_one_succ]
        simp only [gauss]
        simp
      rw [e, mul_one]
      exact cn_add cn_X (h_good j).1
  · exact cn_add cn_X (cn_mul (h_good i).1 (cn_gauss_one _))

end OMA.P_mo_51186

theorem OMA.solution : type_of% @OMA.S_mo_51186.main := by
  intro h
  have h1 := (h OMA.P_mo_51186.a).mpr OMA.P_mo_51186.cn_T 1 1
  have h2 : (OMA.P_mo_51186.a 1).coeff 1 = -1 := OMA.P_mo_51186.c_coeff_one
  rw [h2] at h1
  norm_num at h1
