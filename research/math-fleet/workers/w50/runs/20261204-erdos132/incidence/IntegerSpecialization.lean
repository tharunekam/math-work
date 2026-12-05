module
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section
namespace Erdos132.PolynomialSpecialization

open Finset

variable {σ : Type*}

abbrev Poly (σ : Type*) := MvPolynomial σ ℤ

noncomputable def norm (p q : Poly σ × Poly σ) : Poly σ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- One integer specialization preserves every nonzero squared displacement in a
finite polynomial model. All polynomial identities hold at the same assignment. -/
theorem integer_specialization {Site : Type*} (A : Finset Site) (mark : Site → Poly σ × Poly σ)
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

end Erdos132.PolynomialSpecialization

#print axioms Erdos132.PolynomialSpecialization.integer_specialization
