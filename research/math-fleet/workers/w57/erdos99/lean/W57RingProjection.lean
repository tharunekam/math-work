import W57Minimizer

open Set Metric EuclideanGeometry
open scoped InnerProductSpace

namespace W57.Boundary

/-- A point separated radially from the boundary fits in every offset
ball of radius r whose center is at distance at most a from the origin. -/
theorem interior_in_offset_ball (p c : ℝ²) {a r : ℝ}
    (hp : ‖p‖ < r - a) (hc : ‖c‖ ≤ a) : dist p c < r := by
  rw [dist_eq_norm]
  linarith [norm_sub_le p c]

/-- A boundary point on the radius-R circle fits in the ball of radius r
centered at a·e whenever its projection onto the unit vector e exceeds a.
The offset and radius obey R² = r² + a². -/
theorem boundary_in_offset_ball (p e : ℝ²) {R a r : ℝ}
    (hp : ‖p‖ = R) (he : ‖e‖ = 1) (ha : 0 < a) (hr : 0 < r)
    (hsq : R ^ 2 = r ^ 2 + a ^ 2) (hpr : a < ⟪p, e⟫_ℝ) :
    dist p (a • e) < r := by
  have hcc : ‖a • e‖ = a := by simp [norm_smul, he, abs_of_pos ha]
  have hip : ⟪p, a • e⟫_ℝ = a * ⟪p, e⟫_ℝ := real_inner_smul_right _ _ _
  have hs : dist p (a • e) ^ 2 < r ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hp, hcc, hip]
    nlinarith [mul_lt_mul_of_pos_left hpr ha]
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hr.le h 2)) hs

/-- If every point is either well inside the circle or on its boundary,
some unit-contact component hits every boundary cap of projections at most a.
This follows from global minimality without assuming triangle-freeness. -/
theorem exists_component_all_directions {A : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    {R a : ℝ} (ha : 0 < a) (hr : 0 < diam (A : Set ℝ²) / 2)
    (hsq : R ^ 2 = (diam (A : Set ℝ²) / 2) ^ 2 + a ^ 2)
    (hpart : ∀ p ∈ A, ‖p‖ < diam (A : Set ℝ²) / 2 - a ∨ ‖p‖ = R) :
    ∃ C : (W57.Minimizer.contactGraph A).ConnectedComponent,
      ∀ e : ℝ², ‖e‖ = 1 → ∃ p : ↥A,
        p ∈ C.supp ∧ ‖p.val‖ = R ∧ ⟪p.val, e⟫_ℝ ≤ a := by
  obtain ⟨C, hC⟩ := W57.Minimizer.exists_large_contact_component hA hmin
  refine ⟨C, ?_⟩
  intro e he
  obtain ⟨p, hp, hlarge⟩ := hC (a • e)
  have hnorm : ‖a • e‖ = a := by simp [norm_smul, he, abs_of_pos ha]
  rcases hpart p.val p.property with hi | hb
  · exact False.elim ((not_lt_of_ge hlarge) (interior_in_offset_ball _ _ hi hnorm.le))
  · refine ⟨p, hp, hb, ?_⟩
    by_contra! hlt
    exact (not_lt_of_ge hlarge) (boundary_in_offset_ball _ _ hb he ha hr hsq hlt)

end W57.Boundary

#print axioms W57.Boundary.interior_in_offset_ball
#print axioms W57.Boundary.boundary_in_offset_ball
#print axioms W57.Boundary.exists_component_all_directions
