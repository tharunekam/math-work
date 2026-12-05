import AffineLatticeRare
import IntegerSpecialization

namespace Erdos132.PolynomialSpecialization

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {σ : Type*}

/-- Finite sets whose coordinates, up to a common scale, lie in a freely
generated integral polynomial subring of the reals satisfy the Gaussian
logarithmic bound. There is no bound on the number or degrees of variables. -/
theorem rare_of_polynomial_coordinates (A : Finset Plane) (mark : Plane → Poly σ × Poly σ)
    (value : Poly σ →+* ℝ) (faithful : Function.Injective value)
    (scale : ℝ) (nonzero : scale ≠ 0)
    (coordinates : ∀ x ∈ A, value (mark x).1 = scale * x 0 ∧ value (mark x).2 = scale * x 1) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  have metric (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      value (norm (mark x) (mark y)) = scale^2 * (dist x y)^2 := by
    change value (norm (mark x) (mark y)) = scale^2 * sqDist x y
    rw [sqDist_coords]
    simp only [norm, map_add, map_pow, map_sub, (coordinates x hx).1, (coordinates y hy).1,
      (coordinates x hx).2, (coordinates y hy).2]
    ring
  have separate (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) (ne : x ≠ y) :
      norm (mark x) (mark y) ≠ 0 := by
    intro zero
    have h := metric x hx y hy
    rw [zero, map_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ nonzero) (pow_ne_zero _ (dist_pos.mpr ne).ne')) h.symm
  obtain ⟨t, ht⟩ := integer_specialization A mark separate
  let site (x : Plane) : GaussianDyadic.Site :=
    (MvPolynomial.eval t (mark x).1, MvPolynomial.eval t (mark x).2)
  apply AffineLatticeRare.of_equal_lengths A site
  · intro x hx y hy ne
    simpa only [norm, site, GaussianDyadic.normSq, map_add, map_sub, map_pow] using ht x hx y hy ne
  · intro x hx y hy u hu v hv same
    have identity : norm (mark x) (mark y) = norm (mark u) (mark v) := by
      apply faithful
      rw [metric x hx y hy, metric u hu v hv, same]
    simpa only [norm, site, GaussianDyadic.normSq, map_add, map_sub, map_pow] using
      congrArg (MvPolynomial.eval t) identity

end Erdos132.PolynomialSpecialization

#print axioms Erdos132.PolynomialSpecialization.rare_of_polynomial_coordinates
