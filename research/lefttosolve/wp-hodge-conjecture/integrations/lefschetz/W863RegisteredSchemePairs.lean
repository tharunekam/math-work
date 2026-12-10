import W863RegisteredScheme
import W863SchemePairs

/-! Realize an inclusion of registered algebraic sets by a closed immersion of
reduced projective schemes. The square of inclusions commutes on complex points. -/

namespace W863RegisteredSchemePairs

open CategoryTheory AlgebraicGeometry ComplexSchemeLocus ComplexProjectiveSpace
open OMA.S_wp_hodge_conjecture W863LinearPlanes W863RegisteredScheme

variable {n : ℕ}

private abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
private abbrev Presents (P : Set (Poly n)) (X : Set (HSpace n)) :=
  ∀ M, M ∈ X ↔ ∃ v : Coordinates n, v ≠ 0 ∧ projPt v = M ∧
    ∀ f ∈ P, MvPolynomial.eval v f = 0

private theorem all_equations {P : Set (Poly n)} (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    {X : Set (HSpace n)} (pres : Presents P X) (v : Coordinates n) (hv : v ≠ 0)
    (hx : projPt v ∈ X) : ∀ f ∈ P, MvPolynomial.eval v f = 0 := by
  obtain ⟨w, hw, hM, vanish⟩ := (pres _).mp hx
  have same : vectorToComplexPoint w hw = vectorToComplexPoint v hv := by
    apply (W863SchemeProjectors.homeomorph n).injective
    exact Subtype.ext ((W863SchemeProjectors.homeomorph_vector w hw).trans
      (hM.trans (W863SchemeProjectors.homeomorph_vector v hv).symm))
  apply (vector_mem_polynomialLocus v hv P hP).mp
  rw [← same]
  exact (vector_mem_polynomialLocus w hw P hP).mpr vanish

private theorem union_presents {P Q : Set (Poly n)} (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    {X Y : Set (HSpace n)} (pX : Presents P X) (pY : Presents Q Y) (incl : Y ⊆ X) :
    Presents (P ∪ Q) Y := by
  intro M
  constructor
  · intro hy
    obtain ⟨v, hv, hM, hQ⟩ := (pY M).mp hy
    have vanP := all_equations hP pX v hv (hM.symm ▸ incl hy)
    exact ⟨v, hv, hM, fun f hf => hf.elim (vanP f) (hQ f)⟩
  · rintro ⟨v, hv, hM, h⟩
    exact (pY M).mpr ⟨v, hv, hM, fun f hf => h f (Or.inr hf)⟩

set_option maxHeartbeats 1000000 in
theorem matrixPoint_natural {P Q : Set (MvPolynomial (Fin (n+1)) ℂ)} (h : P ⊆ Q)
    (z : ComplexPoint (closedScheme Q)) :
    matrixPoint P (Point.map (equationsInclusion h) z) = matrixPoint Q z := by
  have point_eq :
      Point.map (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P))
        (Point.map (equationsInclusion h) z) =
      Point.map (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus Q)) z := by
    rw [← Point.map_comp_apply, ClosedComplexLocus.mapOfLE_comp]
  unfold matrixPoint
  exact congrArg (fun x : ComplexPoint (ambient n) => (W863SchemeProjectors.homeomorph n x).val) point_eq

theorem exists_closed_immersion {X Y : Set (HSpace n)} (hX : ProjAlg n X)
    (hY : ProjAlg n Y) (incl : Y ⊆ X) :
    ∃ (B C : Over (Spec (CommRingCat.of ℂ))) (i : C ⟶ B),
      IsClosedImmersion i.left ∧ IsProjective B.hom ∧ IsProjective C.hom ∧
      IsReduced B.left ∧ IsReduced C.left ∧
      ∃ (eX : ComplexPoint B ≃ₜ X) (eY : ComplexPoint C ≃ₜ Y),
        ∀ z : ComplexPoint C, (eX (Point.map i z)).val = (eY z).val := by
  obtain ⟨P, hP, pX⟩ := hX
  obtain ⟨Q, hQ, pY⟩ := hY
  have hPQ : ∀ f ∈ P ∪ Q, ∃ d, f.IsHomogeneous d :=
    fun f hf => hf.elim (hP f) (hQ f)
  have sub : P ⊆ P ∪ Q := fun _ hf => Or.inl hf
  exact ⟨closedScheme P, closedScheme (P ∪ Q), equationsInclusion sub,
    ClosedComplexLocus.mapOfLE_isClosedImmersion _, projective P, projective (P ∪ Q),
    ClosedComplexLocus.scheme_isReduced _ _, ClosedComplexLocus.scheme_isReduced _ _,
    pointsHomeomorph P hP pX, pointsHomeomorph (P ∪ Q) hPQ (union_presents hP pX pY incl),
    fun z => matrixPoint_natural sub z⟩

end W863RegisteredSchemePairs
