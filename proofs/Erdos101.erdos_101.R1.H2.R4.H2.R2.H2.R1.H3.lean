import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1.H3: hypothesis H3 of the reduction
-- Degree counting in the UFD of bivariate real polynomials: two non-associated
-- irreducible factors of degree at least two would force total degree at least four.

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1.H3 := by
  intro F G C hF hG hF2 hG2 hC hC3 hFC hGC
  by_contra hna
  obtain ⟨K, rfl⟩ := hFC
  have hGp : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG
  rcases hGp.dvd_or_dvd hGC with h | h
  · exact hna (hG.associated_of_dvd hF h)
  · obtain ⟨L, rfl⟩ := h
    have hF0 : F ≠ 0 := left_ne_zero_of_mul hC
    have hGL0 : G * L ≠ 0 := right_ne_zero_of_mul hC
    have hG0 : G ≠ 0 := left_ne_zero_of_mul hGL0
    have hL0 : L ≠ 0 := right_ne_zero_of_mul hGL0
    rw [totalDegree_mul_of_isDomain hF0 hGL0, totalDegree_mul_of_isDomain hG0 hL0] at hC3
    omega
