import W863ComponentSections
import W863ProjectiveDimension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! Characterize the registered hyperplane detector condition by the dimension
of the reduced projective scheme belonging to any homogeneous presentation. -/

open CategoryTheory MvPolynomial TopologicalSpace
open OMA.S_wp_hodge_conjecture
open W863LinearPlanes W863Macaulay W863HomogeneousDetectors

namespace AlgebraicGeometry.ComplexSchemeLocus

open ComplexProjectiveSpace ComplexChartLocus

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The Zariski topology on the relevant homogeneous primes is induced by the
ordinary prime spectrum. This also makes every closed subscheme here Noetherian. -/
theorem noetherian_projective_spectrum (n : ℕ) :
    NoetherianSpace (ProjectiveSpectrum (Grading n)) := by
  let f (p : ProjectiveSpectrum (Grading n)) : PrimeSpectrum (W863Macaulay.Poly n) :=
    ⟨p.asHomogeneousIdeal.toIdeal, p.isPrime⟩
  have induced : Topology.IsInducing f := by
    refine ⟨TopologicalSpace.ext_isClosed fun Z => ?_⟩
    rw [isClosed_induced_iff]
    constructor
    · intro hZ
      obtain ⟨s, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus (Grading n) Z).mp hZ
      exact ⟨PrimeSpectrum.zeroLocus s, PrimeSpectrum.isClosed_zeroLocus s, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus T).mp hT
      exact ProjectiveSpectrum.isClosed_zeroLocus (Grading n) s
  exact induced.noetherianSpace

theorem smallSupport_of_scheme_dimension {n k : ℕ} {P : Set (W863Macaulay.Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y)
    (bound : topologicalKrullDim (closedScheme P).left ≤ ((k : ℕ∞) : WithBot ℕ∞)) :
    SmallSupport n k Y := by
  classical
  let incl := (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P)).left
  let point (x : (closedScheme P).left) : ProjectiveSpectrum (Grading n) := comparison n (incl x)
  let : NoetherianSpace (ProjectiveSpectrum (Grading n)) := noetherian_projective_spectrum n
  have intoProj : Topology.IsInducing point :=
    (comparisonIso n).hom.isClosedEmbedding.isInducing.comp incl.isClosedEmbedding.isInducing
  let : NoetherianSpace (closedScheme P).left := intoProj.noetherianSpace
  let B (x : (closedScheme P).left) : Submodule ℂ (Coordinates n) :=
    ((point x).asHomogeneousIdeal.toIdeal.restrictScalars ℂ).comap (rows n)
  have proper (x : (closedScheme P).left) : B x ≠ ⊤ := by
    intro h
    apply not_le_of_gt (projectivePrime_lt_origin (point x))
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : Pi.single i (1 : ℂ) ∈ B x := by rw [h]; exact Submodule.mem_top
    change rows n (Pi.single i (1 : ℂ)) ∈ (point x).asHomogeneousIdeal.toIdeal at hi
    simpa [rows_apply, linearForm, Pi.single_apply, apply_ite] using hi
  have mem (x : (closedScheme P).left) (v : Coordinates n) :
      v ∈ B x ↔ incl x ∈ polynomialLocus ({linearForm v} : Set (W863Macaulay.Poly n)) := by
    change rows n v ∈ (point x).asHomogeneousIdeal ↔
      ({linearForm v} : Set (W863Macaulay.Poly n)) ⊆ (point x).asHomogeneousIdeal
    rw [rows_apply, Set.singleton_subset_iff] <;> rfl
  have closed (v : Coordinates n) : IsClosed {x | v ∈ B x} := by
    have eq : {x | v ∈ B x} =
        incl ⁻¹' (polynomialLocus ({linearForm v} : Set (W863Macaulay.Poly n)) :
          Set (ambient n).left) := Set.ext fun x => mem x v
    rw [eq]
    exact (polynomialLocus ({linearForm v} : Set (W863Macaulay.Poly n))).isClosed.preimage
      incl.continuous
  obtain ⟨L, detects⟩ := W863ComponentSections.detecting_rows B proper closed k bound
  refine ⟨⟨P, pres.1, pres.2⟩, L, ?_⟩
  intro z nz hy
  obtain ⟨w, hw, same, vanish⟩ := (pres.2 _).mp hy
  have reaches : (vectorToComplexPoint w hw).underlying ∈ Set.range incl := by
    rw [show Set.range incl = (polynomialLocus P : Set (ambient n).left) from
      ClosedComplexLocus.scheme_range _ _]
    exact (vector_mem_polynomialLocus w hw P pres.1).mpr vanish
  obtain ⟨x, hx⟩ := reaches
  obtain ⟨i, hi⟩ := detects x
  refine ⟨i, fun hz => hi ((mem x (L i)).mpr ?_)⟩
  rw [hx]
  have homog : ∀ f ∈ ({linearForm (L i)} : Set (W863Macaulay.Poly n)), ∃ d, f.IsHomogeneous d := by
    intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact ⟨1, linearForm_homogeneous _⟩
  apply (vector_mem_polynomialLocus w hw _ homog).mpr
  intro f hf
  obtain ⟨a, _, scale⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hw nz).mp same
  have eqw : w = a • z := funext scale
  rw [Set.mem_singleton_iff.mp hf, eqw,
    W863SegreClosed.eval_smul (linearForm_homogeneous (L i)) a z, eval_linearForm, hz, mul_zero]

theorem smallSupport_iff_scheme_dimension {n k : ℕ} {P : Set (W863Macaulay.Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y) :
    SmallSupport n k Y ↔ topologicalKrullDim (closedScheme P).left ≤ ((k : ℕ∞) : WithBot ℕ∞) :=
  ⟨smallSupport_scheme_dimension pres, smallSupport_of_scheme_dimension pres⟩

end AlgebraicGeometry.ComplexSchemeLocus
