import FormalConjectures.ErdosProblems.«99»

open Set Metric EuclideanGeometry
open scoped InnerProductSpace

namespace W57.Centers

/-- If the endpoints of a chord move by u and w with nonnegative first
variation, their new separation is at least their former separation. -/
private theorem displacement_norm_le (p q u w : ℝ²)
    (h : 0 ≤ ⟪p - q, u - w⟫_ℝ) :
    ‖p - q‖ ≤ ‖(p + u) - (q + w)‖ := by
  have he : (p + u) - (q + w) = (p - q) + (u - w) := by abel
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [he, norm_add_sq_real]
  nlinarith [sq_nonneg ‖u - w‖]

/-- The translation velocity minus the chosen center has strictly negative
first variation on any chord longer than the sum of its two endpoint radii. -/
theorem contracts_chord (c : ℝ² → ℝ²) {p q : ℝ²}
    (hsmall : dist p (c p) + dist q (c q) < dist p q) :
    ⟪p - q, -c p - -c q⟫_ℝ < 0 := by
  by_contra! h
  have hd := displacement_norm_le p q (-c p) (-c q) h
  have hbound : dist p q ≤ dist p (c p) + dist q (c q) := calc
    dist p q = ‖p - q‖ := dist_eq_norm _ _
    _ ≤ ‖(p + -c p) - (q + -c q)‖ := hd
    _ ≤ ‖p + -c p‖ + ‖q + -c q‖ := norm_sub_le _ _
    _ = dist p (c p) + dist q (c q) := by simp only [dist_eq_norm, sub_eq_add_neg]
  exact (not_lt_of_ge hbound) hsmall

/-- This velocity hypothesis is precisely the conclusion supplied for every
diameter minimizer by R2's no_contracting_velocity. On at least one diameter
chord, its two endpoint radii must add to at least the full diameter. -/
theorem exists_diameter_chord {A : Finset ℝ²}
    (hrig : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (c : ℝ² → ℝ²) (hcontact : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → c p = c q) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
      diam (A : Set ℝ²) ≤ dist p (c p) + dist q (c q) := by
  obtain ⟨p, hp, q, hq, hd, hvel⟩ := hrig (fun x => -c x) (by
    intro p hp q hq h1
    simp [hcontact p hp q hq h1])
  refine ⟨p, hp, q, hq, hd, ?_⟩
  by_contra! hsmall
  rw [← hd] at hsmall
  exact (not_lt_of_ge hvel) (contracts_chord c hsmall)

/-- A family of centers constant along contacts cannot cover every vertex by
an open ball of radius half the diameter centered at its assigned center. -/
theorem no_small_contact_centers {A : Finset ℝ²}
    (hrig : ∀ v : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (c : ℝ² → ℝ²) (hcontact : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → c p = c q)
    (hsmall : ∀ p ∈ A, dist p (c p) < diam (A : Set ℝ²) / 2) : False := by
  obtain ⟨p, hp, q, hq, _, hbound⟩ := exists_diameter_chord hrig c hcontact
  linarith [hsmall p hp, hsmall q hq]

end W57.Centers

#print axioms W57.Centers.contracts_chord
#print axioms W57.Centers.exists_diameter_chord
#print axioms W57.Centers.no_small_contact_centers
