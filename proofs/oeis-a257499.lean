import OMAStatements.S_oeis_a257499
import Mathlib

/-!
# A257499 is a permutation of the odd natural numbers

Write c = 6k - 3 + 2(-1)^n. It is odd and positive, and 1 + 2^n c is divisible by 3.
If A(n,k) = 2m+1 then 2^n c = 2(3m+1), so (n, c) is determined by the 2-adic factorisation
of 2(3m+1), and c determines k. Conversely, writing 3m+1 = 2^v o with o odd, the residue of
o modulo 6 is forced by the parity of v and gives k.
-/

namespace OMA.A257499

open OMA.S_oeis_a257499

lemma cval (n k : ℕ) (hk : 1 ≤ k) :
    (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) % 2 = 1 ∧ 0 < (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]; omega
  · rw [h.neg_one_pow]; omega

lemma four_pow (j : ℕ) : ∃ t : ℤ, (4 : ℤ) ^ j = 3 * t + 1 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨4 * t + 1, by rw [pow_succ, ht]; ring⟩

lemma div3 (n k : ℕ) : (3 : ℤ) ∣ 1 + 2 ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) := by
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨t, ht⟩ := four_pow j
    have h2 : (2 : ℤ) ^ (j + j) = 3 * t + 1 := by
      rw [← two_mul, pow_mul]; norm_num; exact ht
    rw [h2, Even.neg_one_pow ⟨j, rfl⟩]
    exact ⟨6 * t * k - t + 2 * k, by ring⟩
  · obtain ⟨t, ht⟩ := four_pow j
    have h2 : (2 : ℤ) ^ (2 * j + 1) = 6 * t + 2 := by
      rw [pow_succ, pow_mul]; norm_num; rw [ht]; ring
    rw [h2, Odd.neg_one_pow ⟨j, rfl⟩]
    exact ⟨12 * t * k - 10 * t + 4 * k - 3, by ring⟩

lemma key (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ m : ℕ, 1 + 2 ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) = 3 * (2 * (m : ℤ) + 1) := by
  obtain ⟨q, hq⟩ := div3 n k
  obtain ⟨h2, hpos⟩ := cval n k hk
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hp : 0 < (2 : ℤ) ^ (n' + 1) * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (n' + 1)) :=
    mul_pos (by positivity) hpos
  have he : (2 : ℤ) ^ (n' + 1) * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (n' + 1))
      = 2 * (2 ^ n' * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (n' + 1))) := by ring
  generalize (2 : ℤ) ^ (n' + 1) * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (n' + 1)) = x at *
  generalize (2 : ℤ) ^ n' * (6 * (k : ℤ) - 3 + 2 * (-1) ^ (n' + 1)) = w at *
  refine ⟨(q / 2).toNat, ?_⟩
  omega

lemma A_eq (n k m : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (h : A n k = 2 * (m : ℤ) + 1) :
    (2 : ℤ) ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) = 2 * (3 * (m : ℤ) + 1) := by
  obtain ⟨m', hm'⟩ := key n k hn hk
  unfold A at h
  rw [hm'] at h
  generalize (2 : ℤ) ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n) = x at *
  omega

lemma aux (a e : ℕ) (c d : ℤ) (hc : c % 2 = 1) (h : 2 ^ a * c = 2 ^ (a + e) * d) : e = 0 := by
  have h2 : c = 2 ^ e * d := by
    have h0 : (2 : ℤ) ^ a ≠ 0 := by positivity
    apply mul_left_cancel₀ h0
    rw [h]; ring
  cases e with
  | zero => rfl
  | succ e =>
    exfalso
    have h3 : c = 2 * (2 ^ e * d) := by rw [h2]; ring
    generalize (2 : ℤ) ^ e * d = w at h3
    omega

lemma two_adic (a b : ℕ) (c d : ℤ) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (h : 2 ^ a * c = 2 ^ b * d) : a = b ∧ c = d := by
  have h0 : ∀ a : ℕ, (2 : ℤ) ^ a ≠ 0 := fun a => by positivity
  rcases le_total a b with hab | hab
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hab
    have he := aux a e c d hc h
    subst he
    exact ⟨rfl, mul_left_cancel₀ (h0 a) h⟩
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hab
    have he := aux b e d c hd h.symm
    subst he
    exact ⟨rfl, mul_left_cancel₀ (h0 b) h⟩

lemma uniq (m n k n' k' : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hn' : 1 ≤ n') (hk' : 1 ≤ k')
    (h : A n k = 2 * (m : ℤ) + 1) (h' : A n' k' = 2 * (m : ℤ) + 1) : n = n' ∧ k = k' := by
  have e1 := A_eq n k m hn hk h
  have e2 := A_eq n' k' m hn' hk' h'
  obtain ⟨hnn, hcc⟩ := two_adic n n' _ _ (cval n k hk).1 (cval n' k' hk').1 (e1.trans e2.symm)
  subst hnn
  refine ⟨rfl, ?_⟩
  have : (k : ℤ) = k' := by linarith
  exact_mod_cast this

lemma exist (m : ℕ) : ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ A n k = 2 * (m : ℤ) + 1 := by
  obtain ⟨v, o, ho, hvo⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * m + 1) (by omega)
  have hz : (2 : ℤ) ^ (v + 1) * (o : ℤ) = 2 * (3 * (m : ℤ) + 1) := by
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hvo
    push_cast at hcast
    rw [pow_succ]
    linear_combination (-2 : ℤ) * hcast
  have hm3 : (2 ^ v % 3 * (o % 3)) % 3 = 1 := by
    rw [← Nat.mul_mod, ← hvo]; omega
  obtain ⟨r, rfl⟩ := ho
  have hk : ∃ k : ℕ, 1 ≤ k ∧ ((2 * r + 1 : ℕ) : ℤ) = 6 * (k : ℤ) - 3 + 2 * (-1) ^ (v + 1) := by
    rcases Nat.even_or_odd v with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hp : 2 ^ (j + j) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
      rw [hp] at hm3
      refine ⟨(2 * r + 1 + 5) / 6, by omega, ?_⟩
      rw [Odd.neg_one_pow ⟨j, by ring⟩]
      push_cast
      omega
    · have hp : 2 ^ (2 * j + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      rw [hp] at hm3
      refine ⟨(2 * r + 1 + 1) / 6, by omega, ?_⟩
      rw [Even.neg_one_pow ⟨j + 1, by ring⟩]
      push_cast
      omega
  obtain ⟨k, hk1, hk2⟩ := hk
  refine ⟨v + 1, k, by omega, hk1, ?_⟩
  unfold A
  rw [← hk2, hz]
  omega

end OMA.A257499

open OMA.S_oeis_a257499 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257499.main := by
  refine ⟨fun n k _ _ => OMA.A257499.div3 n k, ?_, ?_⟩
  · intro n k hn hk
    obtain ⟨m, hm⟩ := OMA.A257499.key n k hn hk
    refine ⟨m, ?_⟩
    unfold A
    rw [hm]
    omega
  · intro m
    obtain ⟨n, k, hn, hk, h⟩ := OMA.A257499.exist m
    refine ⟨(n, k), ⟨hn, hk, h⟩, ?_⟩
    rintro ⟨n', k'⟩ ⟨hn', hk', h'⟩
    obtain ⟨e1, e2⟩ := OMA.A257499.uniq m n' k' n k hn' hk' hn hk h' h
    rw [e1, e2]
