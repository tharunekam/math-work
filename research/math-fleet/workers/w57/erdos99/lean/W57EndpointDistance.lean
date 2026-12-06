import W57DisplacementInjective

open Set Metric EuclideanGeometry
open scoped Classical InnerProductSpace

namespace W57.DiameterVectors

/-- Matching the starts (or the ends) of two oriented diameter chords is
a 1-Lipschitz map of their displacement vectors. -/
theorem endpoint_distances_le {p q r s : ℝ²}
    (hps : dist p s ≤ dist p q) (hrq : dist r q ≤ dist r s) :
    dist p r ≤ ‖(p - q) - (r - s)‖ ∧ dist q s ≤ ‖(p - q) - (r - s)‖ := by
  have h1 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hps
  have h2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hrq
  simp only [dist_eq_norm, norm_sub_sq_real] at h1 h2
  have hdot : ⟪p - r, q - s⟫_ℝ ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  rw [show (p - q) - (r - s) = (p - r) - (q - s) by abel]
  simp only [dist_eq_norm]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real (p-r) (q-s)]
    nlinarith only [hdot, sq_nonneg ‖q-s‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real (p-r) (q-s)]
    nlinarith only [hdot, sq_nonneg ‖p-r‖]

end W57.DiameterVectors

#print axioms W57.DiameterVectors.endpoint_distances_le
