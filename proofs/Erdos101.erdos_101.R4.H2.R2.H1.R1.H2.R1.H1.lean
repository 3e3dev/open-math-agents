import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R1

/-! Double counting. Every point `p` is the mark of at most `|V|` lines of `B`, since each such
line is spanned by `p` and another point of `V`. With `a = δ/3`, if the marks in `S` carry fewer
than `a|V|^2` lines, the exterior points carry more than `2a|V|^2`; the unpopular ones carry at
most `a|V|^2`, so the popular ones carry more than `a|V|^2`, and there are more than `a|V|`
of them. -/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1

open EuclideanGeometry
open scoped Classical

lemma fibre_le (V : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (m : AffineSubspace ℝ ℝ² → ℝ²) (hm : ∀ L ∈ B, m L ∈ V ∧ m L ∈ L) (p : ℝ²) :
    (B.filter (fun L => m L = p)).card ≤ V.card := by
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := V) (f := fun q => line[ℝ, p, q]))
  intro L hL
  obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
  have hpL : p ∈ L := hmp ▸ (hm L hLB).2
  obtain ⟨⟨x, hx, y, hy, hxy, rfl⟩, _⟩ := hB L hLB
  have hxL : x ∈ line[ℝ, x, y] := left_mem_affineSpan_pair ℝ x y
  have hyL : y ∈ line[ℝ, x, y] := right_mem_affineSpan_pair ℝ x y
  by_cases hpx : p = x
  · subst hpx
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · exact Finset.mem_image.mpr ⟨x, hx,
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hxL hpx⟩

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1

open OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1 EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1.H1 := by
  intro δ hδ
  refine ⟨δ / 3, by positivity, ?_⟩
  intro V S B hcard hB m hm
  by_cases hS : δ / 3 * (V.card : ℝ) ^ 2 ≤ (B.filter (fun L => m L ∈ S)).card
  · exact Or.inl hS
  right
  rw [not_le] at hS
  set N : ℝ := (V.card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  let c : ℝ² → ℕ := fun p => (B.filter (fun L => m L = p)).card
  let T := (V \ S).filter (fun p => δ / 3 * N ≤ (c p : ℝ))
  have hTV : T ⊆ V := fun p hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have hTS : Disjoint T S := by
    refine Finset.disjoint_left.mpr fun p hp => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
  refine ⟨T, hTV, hTS, ?_, fun p hp => (Finset.mem_filter.mp hp).2⟩
  -- split B
  have h1 : (B.filter (fun L => m L ∈ S)).card + (B.filter (fun L => ¬ m L ∈ S)).card
      = B.card := by
    have := Finset.sum_filter_add_sum_filter_not B (fun L => m L ∈ S) (fun _ => 1)
    simpa using this
  have h2 : (B.filter (fun L => ¬ m L ∈ S)).card ≤ ∑ p ∈ V \ S, c p := by
    rw [Finset.card_eq_sum_card_fiberwise (f := m) (t := V \ S)]
    · refine Finset.sum_le_sum fun p _ => Finset.card_le_card ?_
      intro L hL
      obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL1).1, hL2⟩
    · intro L hL
      obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_sdiff.mpr ⟨(hm L hL1).1, hL2⟩
  have h3 : ∑ p ∈ V \ S, (c p : ℝ) = ∑ p ∈ T, (c p : ℝ)
      + ∑ p ∈ (V \ S).filter (fun p => ¬ δ / 3 * N ≤ (c p : ℝ)), (c p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h4 : ∑ p ∈ T, (c p : ℝ) ≤ T.card * N := by
    have := Finset.sum_le_card_nsmul T (fun p => (c p : ℝ)) N
      (fun p _ => by
        have hf := fibre_le V B hB m hm p
        rw [hN]
        exact_mod_cast hf)
    simpa using this
  have h5 : ∑ p ∈ (V \ S).filter (fun p => ¬ δ / 3 * N ≤ (c p : ℝ)), (c p : ℝ)
      ≤ N * (δ / 3 * N) := by
    have := Finset.sum_le_card_nsmul
      ((V \ S).filter (fun p => ¬ δ / 3 * N ≤ (c p : ℝ))) (fun p => (c p : ℝ)) (δ / 3 * N)
      (fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le)
    refine this.trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hf : ((V \ S).filter (fun p => ¬ δ / 3 * N ≤ (c p : ℝ))).card ≤ V.card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    rw [hN]
    exact_mod_cast hf
  have h1' : ((B.filter (fun L => m L ∈ S)).card : ℝ)
      + ((B.filter (fun L => ¬ m L ∈ S)).card : ℝ) = B.card := by exact_mod_cast h1
  have h2' : ((B.filter (fun L => ¬ m L ∈ S)).card : ℝ) ≤ ∑ p ∈ V \ S, (c p : ℝ) := by
    exact_mod_cast h2
  have key : δ / 3 * N * N ≤ T.card * N := by nlinarith
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact le_of_mul_le_mul_right key hpos
