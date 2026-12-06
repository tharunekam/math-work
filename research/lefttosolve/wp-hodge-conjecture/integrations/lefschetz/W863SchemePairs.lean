import W863SchemeZeroLocus

/-! Inclusions of reduced projective zero loci commute with the ambient coordinate comparison. -/

open CategoryTheory MvPolynomial TopologicalSpace

namespace AlgebraicGeometry.ClosedComplexLocus

variable {B : Over (Spec (CommRingCat.of ℂ))} {S T : Closeds B.left}

/-- A containment of closed subsets induces an inclusion over the original base. -/
noncomputable def mapOfLE (h : S ≤ T) : scheme B S ⟶ scheme B T :=
  Over.homMk (Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.vanishingIdeal_antimono h))
    (Scheme.IdealSheafData.inclusion_subschemeι_assoc _ B.hom)

theorem mapOfLE_comp (h : S ≤ T) : mapOfLE h ≫ inclusion B T = inclusion B S :=
  Over.OverMorphism.ext (Scheme.IdealSheafData.inclusion_subschemeι _)

instance mapOfLE_isClosedImmersion (h : S ≤ T) : IsClosedImmersion (mapOfLE h).left := by
  let : IsClosedImmersion ((mapOfLE h).left ≫ (inclusion B T).left) := by
    change IsClosedImmersion (Scheme.IdealSheafData.inclusion
      (Scheme.IdealSheafData.vanishingIdeal_antimono h) ≫
      (Scheme.IdealSheafData.vanishingIdeal T).subschemeι)
    rw [Scheme.IdealSheafData.inclusion_subschemeι]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (inclusion B T).left

end AlgebraicGeometry.ClosedComplexLocus

namespace AlgebraicGeometry.ComplexSchemeLocus

open ComplexProjectiveSpace ComplexChartLocus

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {P Q : Set (MvPolynomial (Fin (n + 1)) ℂ)}

theorem polynomialLocus_antimono (h : P ⊆ Q) : polynomialLocus Q ≤ polynomialLocus P :=
  fun _ hx => ProjectiveSpectrum.zeroLocus_anti_mono (Grading n) h hx

/-- Adding homogeneous equations gives an actual closed immersion of schemes. -/
noncomputable abbrev equationsInclusion (h : P ⊆ Q) : closedScheme Q ⟶ closedScheme P :=
  ClosedComplexLocus.mapOfLE (polynomialLocus_antimono h)

/-- Inclusion of analytic points commutes with the subspace inclusion of projective lines. -/
theorem zeroLocusHomeomorph_natural (h : P ⊆ Q) (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (hQ : ∀ f ∈ Q, ∃ d, f.IsHomogeneous d) (z : ComplexPoint (closedScheme Q)) :
    (zeroLocusHomeomorph P hP (Point.map (equationsInclusion h) z)).val =
      (zeroLocusHomeomorph Q hQ z).val := by
  apply (projectivizationHomeomorphComplexPoint n).injective
  rw [zeroLocusHomeomorph_inclusion, zeroLocusHomeomorph_inclusion,
    ← Point.map_comp_apply, ClosedComplexLocus.mapOfLE_comp]

theorem mk_mem_coordinateLocus (P : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d) (v : CoordinateSpace n) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ coordinateLocus P ↔ ∀ f ∈ P, eval v f = 0 :=
  (coordinateLocus_iff P hP _).trans (vector_mem_polynomialLocus v hv P hP)

theorem coordinateLocus_union (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (hQ : ∀ f ∈ Q, ∃ d, f.IsHomogeneous d) :
    coordinateLocus (P ∪ Q) = coordinateLocus P ∩ coordinateLocus Q := by
  have hPQ : ∀ f ∈ P ∪ Q, ∃ d, f.IsHomogeneous d :=
    fun f hf => hf.elim (hP f) (hQ f)
  ext w
  induction w using Projectivization.ind with
  | h v hv =>
    rw [Set.mem_inter_iff, mk_mem_coordinateLocus _ hPQ v hv,
      mk_mem_coordinateLocus _ hP v hv, mk_mem_coordinateLocus _ hQ v hv]
    exact ⟨fun a => ⟨fun f hf => a f (Or.inl hf), fun f hf => a f (Or.inr hf)⟩,
      fun a f hf => hf.elim (a.1 f) (a.2 f)⟩

/-- Extra ambient equations are redundant on a support contained in the ambient variety. -/
theorem coordinateLocus_union_of_subset (hP : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (hQ : ∀ f ∈ Q, ∃ d, f.IsHomogeneous d) (h : coordinateLocus Q ⊆ coordinateLocus P) :
    coordinateLocus (P ∪ Q) = coordinateLocus Q :=
  (coordinateLocus_union hP hQ).trans (Set.inter_eq_right.mpr h)

end AlgebraicGeometry.ComplexSchemeLocus
