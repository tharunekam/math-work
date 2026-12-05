import AffineLatticeRare
import Mathlib.Algebra.MvPolynomial.Funext

namespace Erdos132.PolynomialSpecialization

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {σ : Type*}

abbrev Poly (σ : Type*) := MvPolynomial σ ℤ

noncomputable def norm (p q : Poly σ × Poly σ) : Poly σ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- One integer specialization preserves every nonzero squared displacement in a
finite polynomial model. All polynomial identities hold at the same assignment. -/
theorem integer_specialization (A : Finset Plane) (mark : Plane → Poly σ × Poly σ)
    (separate : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → norm (mark x) (mark y) ≠ 0) :
    ∃ t : σ → ℤ, ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      MvPolynomial.eval t (norm (mark x) (mark y)) ≠ 0 := by
  classical
  let P : Poly σ := ∏ e ∈ A.offDiag, norm (mark e.1) (mark e.2)
  have nz : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    obtain ⟨hx, hy, ne⟩ := Finset.mem_offDiag.mp he
    exact separate e.1 hx e.2 hy ne
  have witness : ∃ t : σ → ℤ, MvPolynomial.eval t P ≠ 0 := by
    by_contra! h
    apply nz
    apply MvPolynomial.funext
    intro t
    simpa only [map_zero] using h t
  obtain ⟨t, ht⟩ := witness
  refine ⟨t, ?_⟩
  have product : (∏ e ∈ A.offDiag, MvPolynomial.eval t (norm (mark e.1) (mark e.2))) ≠ 0 := by
    simpa only [P, map_prod] using ht
  intro x hx y hy ne
  exact (Finset.prod_ne_zero_iff.mp product) (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, ne⟩)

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

#print axioms Erdos132.PolynomialSpecialization.integer_specialization
#print axioms Erdos132.PolynomialSpecialization.rare_of_polynomial_coordinates
