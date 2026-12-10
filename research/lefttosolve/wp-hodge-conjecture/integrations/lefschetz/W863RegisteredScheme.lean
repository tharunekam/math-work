import W863SchemeProjectors
import W863SchemeZeroLocus

/-! Realize a registered projective algebraic set as the analytic points of a
closed subscheme of projective space. The map to the matrix space is explicit. -/

namespace W863RegisteredScheme

open CategoryTheory AlgebraicGeometry ComplexProjectiveSpace ComplexSchemeLocus
open OMA.S_wp_hodge_conjecture W863LinearPlanes

variable {n : ℕ}

private noncomputable abbrev closedInclusion (P : Set (MvPolynomial (Fin (n + 1)) ℂ)) :=
  ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P)

/-- The defining closed immersion is a projective presentation over the complex field. -/
theorem projective (P : Set (MvPolynomial (Fin (n + 1)) ℂ)) :
    IsProjective (closedScheme P).hom := by
  exact ⟨⟨{ ambientDimension := n
            immersion := (closedInclusion P).left
            isClosedImmersion := ClosedComplexLocus.inclusion_isClosedImmersion _ _
            immersion_toBase := rfl }⟩⟩

/-- The registered matrix corresponding to the ambient complex point of the subscheme. -/
noncomputable def matrixPoint (P : Set (MvPolynomial (Fin (n + 1)) ℂ)) :
    ComplexPoint (closedScheme P) → HSpace n :=
  fun z => (W863SchemeProjectors.homeomorph n (Point.map (closedInclusion P) z)).val

theorem isEmbedding_matrixPoint (P : Set (MvPolynomial (Fin (n + 1)) ℂ)) :
    Topology.IsEmbedding (matrixPoint P) :=
  Topology.IsEmbedding.subtypeVal.comp
    ((W863SchemeProjectors.homeomorph n).isEmbedding.comp
      (ComplexPoint.isEmbedding_map_of_closedImmersion (closedInclusion P)))

/-- The matrix image on complex points agrees with every homogeneous presentation
of the registered set, including the empty set. -/
theorem range_matrixPoint (P : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d) {Y : Set (HSpace n)}
    (hY : ∀ M, M ∈ Y ↔ ∃ v : Coordinates n, v ≠ 0 ∧ projPt v = M ∧
      ∀ f ∈ P, MvPolynomial.eval v f = 0) :
    Set.range (matrixPoint P) = Y := by
  ext M
  constructor
  · rintro ⟨z, rfl⟩
    let x := Point.map (closedInclusion P) z
    have hx : x ∈ ClosedComplexLocus.locus (ambient n) (polynomialLocus P) := by
      rw [← ClosedComplexLocus.range_inclusion]
      exact ⟨z, rfl⟩
    obtain ⟨v, hv⟩ := surjective_vectorToComplexPoint x
    apply (W863SchemeProjectors.mem_iff_zero_coordinates P hY x).mpr
    refine ⟨v.val, v.property, hv, (vector_mem_polynomialLocus v.val v.property P hP).mp ?_⟩
    change vectorToComplexPoint v.val v.property = x at hv
    change x.underlying ∈ polynomialLocus P at hx
    exact hv.symm ▸ hx
  · intro hM
    obtain ⟨v, hv, hproj, eqs⟩ := (hY M).mp hM
    have hx : vectorToComplexPoint v hv ∈ ClosedComplexLocus.locus (ambient n) (polynomialLocus P) :=
      (vector_mem_polynomialLocus v hv P hP).mpr eqs
    rw [← ClosedComplexLocus.range_inclusion] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, (congrArg (fun x => (W863SchemeProjectors.homeomorph n x).val) hz).trans
      ((W863SchemeProjectors.homeomorph_vector v hv).trans hproj)⟩

noncomputable def pointsHomeomorph (P : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d) {Y : Set (HSpace n)}
    (hY : ∀ M, M ∈ Y ↔ ∃ v : Coordinates n, v ≠ 0 ∧ projPt v = M ∧
      ∀ f ∈ P, MvPolynomial.eval v f = 0) :
    ComplexPoint (closedScheme P) ≃ₜ Y :=
  (isEmbedding_matrixPoint P).toHomeomorph.trans (Homeomorph.setCongr (range_matrixPoint P hP hY))

@[simp] theorem pointsHomeomorph_apply (P : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d) {Y : Set (HSpace n)}
    (hY : ∀ M, M ∈ Y ↔ ∃ v : Coordinates n, v ≠ 0 ∧ projPt v = M ∧
      ∀ f ∈ P, MvPolynomial.eval v f = 0) (z : ComplexPoint (closedScheme P)) :
    (pointsHomeomorph P hP hY z).val = matrixPoint P z := rfl

/-- Existence follows from the registered algebraicity predicate alone. -/
theorem exists_projective_scheme {Y : Set (HSpace n)} (hY : ProjAlg n Y) :
    ∃ B : Over (Spec (CommRingCat.of ℂ)), IsProjective B.hom ∧ IsReduced B.left ∧
      Nonempty (ComplexPoint B ≃ₜ Y) := by
  obtain ⟨P, hP, hY⟩ := hY
  exact ⟨closedScheme P, projective P, ClosedComplexLocus.scheme_isReduced _ _,
    ⟨pointsHomeomorph P hP hY⟩⟩

end W863RegisteredScheme
