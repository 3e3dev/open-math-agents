import OMAStatements.S_mo_115317
import Mathlib

/-!
# MathOverflow 115317: the bounds do not force real eigenvalues

Counterexample with n = 3: a i = 1, c i = 4/5, C i j = -125/128 off the diagonal.
Every off-diagonal coefficient is then b = -5/16, and the vector with
v (i, 0) = 1 + I/2, v (i, 1) = -1 + I/2 is an eigenvector for z = I/2.
-/

open OMA.S_mo_115317

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115317.main) := by
  intro h
  have key := h 3 (fun _ => 1) (fun _ => 4 / 5)
    (fun i j => if i = j then 0 else -125 / 128)
    (by intro i; norm_num)
    (by
      intro i j
      constructor
      · by_cases hij : i = j
        · simp [hij]
        · have hji : ¬ j = i := fun e => hij e.symm
          simp [hij, hji]
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, if_false]
          rw [abs_lt]; constructor <;> norm_num)
    (Complex.I / 2)
    ⟨fun p => if p.2 = 0 then 1 + Complex.I / 2 else -1 + Complex.I / 2, by
      constructor
      · intro hv
        have h0 := congrFun hv (0, 0)
        have h1 := congrArg Complex.re h0
        simp at h1
      · funext p
        obtain ⟨i, s⟩ := p
        fin_cases i <;> fin_cases s <;>
          simp [Matrix.mulVec, dotProduct, giuliaMatrix, Fintype.sum_prod_type,
            Fin.sum_univ_three, Fin.sum_univ_two, Complex.ext_iff] <;>
          norm_num⟩
  simp at key
