import OMAStatements.S_mo_432164
import Mathlib

/-!
# MathOverflow 432164

Part 1: reduction mod `m` maps the image mod `m * p` onto the image mod `m`,
with fibres of size at most `p`.
Part 2: `P = 2 X ^ 3 + 1`, `p = 2`, `n = 2`: two units mod 4, three units mod 8.
-/

open Polynomial

namespace OMA.S_mo_432164

lemma red_eval (P : ℤ[X]) (m p : ℕ) (x : ZMod (m * p)) :
    ZMod.castHom (dvd_mul_right m p) (ZMod m)
        (P.eval₂ (Int.castRingHom (ZMod (m * p))) x)
      = P.eval₂ (Int.castRingHom (ZMod m))
          (ZMod.castHom (dvd_mul_right m p) (ZMod m) x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

lemma part1 (P : ℤ[X]) (m p : ℕ) [NeZero m] [NeZero p] :
    (imageSet P m).card ≤ (imageSet P (m * p)).card ∧
      (imageSet P (m * p)).card ≤ p * (imageSet P m).card := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · have hsub : imageSet P m ⊆
        (imageSet P (m * p)).image (ZMod.castHom (dvd_mul_right m p) (ZMod m)) := by
      intro y hy
      simp only [imageSet, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := ZMod.castHom_surjective (dvd_mul_right m p) x
      exact ⟨_, ⟨x', rfl⟩, red_eval P m p x'⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · apply Finset.card_le_mul_card_image_of_maps_to
      (f := ZMod.castHom (dvd_mul_right m p) (ZMod m))
    · intro y hy
      simp only [imageSet, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨x, rfl⟩ := hy
      exact ⟨_, (red_eval P m p x).symm⟩
    · intro a _
      refine le_of_le_of_eq ?_ (Finset.card_range p)
      apply Finset.card_le_card_of_injOn (fun y : ZMod (m * p) => y.val / m)
      · intro y _
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.div_lt_of_lt_mul (ZMod.val_lt y)
      · intro y hy y' hy' hdiv
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy hy'
        have h1 : ZMod.castHom (dvd_mul_right m p) (ZMod m) y
            = ZMod.castHom (dvd_mul_right m p) (ZMod m) y' := hy.2.trans hy'.2.symm
        rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val,
          ZMod.natCast_eq_natCast_iff'] at h1
        simp only at hdiv
        apply ZMod.val_injective
        rw [← Nat.div_add_mod y.val m, ← Nat.div_add_mod y'.val m, hdiv, h1]

lemma img4 : imageSet (2 * X ^ 3 + 1 : ℤ[X]) (2 ^ 2)
    = Finset.univ.image (fun x : ZMod (2 ^ 2) => 2 * x ^ 3 + 1) := by
  unfold imageSet
  congr 1
  funext x
  simp [eval₂_add, eval₂_mul, eval₂_pow]

lemma img8 : imageSet (2 * X ^ 3 + 1 : ℤ[X]) (2 ^ (2 + 1))
    = Finset.univ.image (fun x : ZMod (2 ^ (2 + 1)) => 2 * x ^ 3 + 1) := by
  unfold imageSet
  congr 1
  funext x
  simp [eval₂_add, eval₂_mul, eval₂_pow]

end OMA.S_mo_432164

open OMA.S_mo_432164 in
theorem OMA.solution : type_of% @OMA.S_mo_432164.main := by
  refine ⟨fun P m p _ _ => part1 P m p, 2 * X ^ 3 + 1, 2, 2, Nat.prime_two, by norm_num, ?_⟩
  unfold unitsInImage
  rw [img4, img8]
  decide
