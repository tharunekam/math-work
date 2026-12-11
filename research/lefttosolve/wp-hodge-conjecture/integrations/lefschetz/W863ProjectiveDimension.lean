import W863SchemeZeroLocus
import W863HomogeneousDetectors
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Dimension of the reduced projective subscheme attached to a homogeneous presentation. -/

open CategoryTheory MvPolynomial
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863ConeVertex W863HomogeneousDetectors

namespace AlgebraicGeometry.ComplexSchemeLocus

open ComplexProjectiveSpace ComplexChartLocus

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def originPrime (n : ℕ) : PrimeSpectrum (W863ConeVertex.Poly n) :=
  ⟨MvPolynomial.idealOfVars (Fin (n+1)) ℂ, by
    rw [idealOfVars_eq_ker]
    exact RingHom.ker_isPrime _⟩

private theorem mem_origin {n : ℕ} (f : W863ConeVertex.Poly n) :
    f ∈ (originPrime n).asIdeal ↔ coeff 0 f = 0 := by
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ _
  rw [idealOfVars_eq_ker, RingHom.mem_ker, eval_zero, constantCoeff_eq]

/-- Adjoining the cone origin strictly extends a relevant homogeneous prime. -/
theorem projectivePrime_lt_origin {n : ℕ} (x : ProjectiveSpectrum (Grading n)) :
    x.asHomogeneousIdeal.toIdeal < MvPolynomial.idealOfVars (Fin (n+1)) ℂ := by
  change x.asHomogeneousIdeal.toIdeal < (originPrime n).asIdeal
  refine lt_of_le_not_ge ?_ ?_
  · intro f hf
    apply (mem_origin f).mpr
    by_contra hn
    have hc : (C (coeff 0 f) : W863ConeVertex.Poly n) ∈ x.asHomogeneousIdeal.toIdeal := by
      have part := x.asHomogeneousIdeal.isHomogeneous 0 hf
      change (MvPolynomial.decomposition.decompose' f 0 : W863ConeVertex.Poly n) ∈
        x.asHomogeneousIdeal.toIdeal at part
      rwa [MvPolynomial.decomposition.decompose'_apply, homogeneousComponent_zero] at part
    apply x.isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    simpa only [← map_mul, inv_mul_cancel₀ hn, map_one] using
      x.asHomogeneousIdeal.toIdeal.mul_mem_left (C ((coeff 0 f)⁻¹)) hc
  · intro h
    apply x.not_irrelevant_le
    intro f hf
    exact h ((mem_origin f).mpr ((ProjectiveSpace.mem_irrelevant_iff_coeff_zero f).mp hf))

private noncomputable def inclusionToProj {n : ℕ} (P : Set (W863ConeVertex.Poly n)) :
    (closedScheme P).left ⟶ OkaProjectiveSpace n ℂ :=
  (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P)).left ≫ (comparisonIso n).hom

private theorem inclusionToProj_closed {n : ℕ} (P : Set (W863ConeVertex.Poly n)) :
    Topology.IsClosedEmbedding (inclusionToProj P) :=
  (comparisonIso n).hom.isClosedEmbedding.comp
    (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P)).left.isClosedEmbedding

private noncomputable def affinePoint {n : ℕ} {P : Set (W863ConeVertex.Poly n)}
    (x : ((closedScheme P).left)ᵒᵈ) :
    PrimeSpectrum.zeroLocus (Ideal.span P : Set (W863ConeVertex.Poly n)) := by
  let z : ProjectiveSpectrum (Grading n) := inclusionToProj P (OrderDual.ofDual x)
  refine ⟨⟨z.asHomogeneousIdeal.toIdeal, z.isPrime⟩, Ideal.span_le.mpr ?_⟩
  have membership : (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P)).left
      (OrderDual.ofDual x) ∈ polynomialLocus P := by
    have h : (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P)).left
        (OrderDual.ofDual x) ∈ Set.range (ClosedComplexLocus.inclusion (ambient n) (polynomialLocus P)).left :=
      ⟨OrderDual.ofDual x, rfl⟩
    exact (Set.ext_iff.mp (ClosedComplexLocus.scheme_range (ambient n) (polynomialLocus P)) _).mp h
  exact membership

private theorem affinePoint_strictMono {n : ℕ} (P : Set (W863ConeVertex.Poly n)) :
    StrictMono (affinePoint (P := P)) := by
  have iff_le (x y : ((closedScheme P).left)ᵒᵈ) :
      affinePoint x ≤ affinePoint y ↔ x ≤ y := by
    let a : ProjectiveSpectrum (Grading n) := inclusionToProj P (OrderDual.ofDual x)
    let b : ProjectiveSpectrum (Grading n) := inclusionToProj P (OrderDual.ofDual y)
    calc
      affinePoint x ≤ affinePoint y ↔ a.asHomogeneousIdeal.toIdeal ≤ b.asHomogeneousIdeal.toIdeal := by
        unfold affinePoint
        rfl
      _ ↔ a ≤ b := by
        rw [HomogeneousIdeal.toIdeal_le_toIdeal_iff]
        exact ProjectiveSpectrum.as_ideal_le_as_ideal a b
      _ ↔ x ≤ y := by
        rw [ProjectiveSpectrum.le_iff_mem_closure, ← specializes_iff_mem_closure]
        change a ⤳ b ↔ OrderDual.ofDual x ⤳ OrderDual.ofDual y
        exact (inclusionToProj_closed P).isInducing.specializes_iff
  intro x y h
  exact lt_of_le_not_ge ((iff_le x y).mpr h.le) (fun e => h.not_ge ((iff_le y x).mp e))

private theorem cancel_height {h : ℕ∞} {k : ℕ} (step : h + 1 ≤ ((k+1 : ℕ) : ℕ∞)) :
    h ≤ (k : ℕ∞) := by
  cases h with
  | top => simp at step
  | coe r =>
    have hn : r + 1 ≤ k + 1 := by exact_mod_cast step
    exact_mod_cast Nat.le_of_succ_le_succ hn

/-- A bound on the cone vertex whenever the equations vanish at the origin
bounds the Zariski dimension of their actual reduced projective subscheme. -/
theorem scheme_dimension_of_vertex {n k : ℕ} (P : Set (W863ConeVertex.Poly n))
    (height_bound : (∀ f ∈ Ideal.span P, eval (0 : Fin (n+1) → ℂ) f = 0) →
      (vertex (Ideal.span P)).height ≤ ((k+1 : ℕ) : ℕ∞)) :
    topologicalKrullDim (closedScheme P).left ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
  rw [Scheme.topologicalKrullDim_eq_orderKrullDim, ← Order.krullDim_orderDual,
    Order.krullDim_eq_iSup_height]
  apply iSup_le
  intro x
  let I := Ideal.span P
  let e := I.primeSpectrumQuotientOrderIsoZeroLocus
  let f := e.symm ∘ affinePoint (P := P)
  have mono : StrictMono f := e.symm.strictMono.comp (affinePoint_strictMono P)
  have below : (affinePoint x).val < originPrime n :=
    projectivePrime_lt_origin (inclusionToProj P (OrderDual.ofDual x))
  have at_origin : I ≤ (originPrime n).asIdeal := (affinePoint x).property.trans below.le
  let o : PrimeSpectrum.zeroLocus (I : Set (W863ConeVertex.Poly n)) :=
    ⟨originPrime n, at_origin⟩
  have precedes : f x < e.symm o := e.symm.strictMono (show affinePoint x < o from below)
  have bound : (vertex I).height ≤ ((k+1 : ℕ) : ℕ∞) := by
    apply height_bound
    intro g hg
    rw [← RingHom.mem_ker, ← idealOfVars_eq_ker]
    exact at_origin hg
  have vertex_id : (e.symm o).asIdeal = vertex I := rfl
  have step : Order.height x + 1 ≤ ((k+1 : ℕ) : ℕ∞) := calc
    _ ≤ Order.height (f x) + 1 :=
      add_le_add (Order.height_le_height_apply_of_strictMono f mono x) le_rfl
    _ ≤ Order.height (e.symm o) := Order.height_add_one_le precedes
    _ = (vertex I).height := by rw [← PrimeSpectrum.height_eq_orderHeight, vertex_id]
    _ ≤ _ := bound
  exact WithBot.coe_le_coe.mpr (cancel_height step)

/-- The registered hyperplane condition bounds the scheme for every homogeneous
presentation, including a presentation with empty complex zero locus. -/
theorem smallSupport_scheme_dimension {n k : ℕ} {P : Set (W863ConeVertex.Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y) (small : SmallSupport n k Y) :
    topologicalKrullDim (closedScheme P).left ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
  apply scheme_dimension_of_vertex P
  intro origin
  obtain ⟨_, L, avoids⟩ := small
  apply W863ConeVertex.height_le (Ideal.span P) (fun i => W863Macaulay.linearForm (L i)) origin
  · intro i
    rw [W863Macaulay.eval_linearForm]
    simp
  · intro z hz hL
    by_contra nz
    have hy : projPt z ∈ Y := (pres.2 _).mpr
      ⟨z, nz, rfl, fun g hg => hz g (Ideal.subset_span hg)⟩
    obtain ⟨i, hit⟩ := avoids z nz hy
    exact hit (by simpa only [W863Macaulay.eval_linearForm] using hL i)

/-- Every reduced closure of a point, in particular each irreducible component,
obeys the same registered dimension bound. -/
theorem smallSupport_component_dimension {n k : ℕ} {P : Set (W863ConeVertex.Poly n)}
    {Y : Set (HSpace n)} (pres : Presents P Y) (small : SmallSupport n k Y)
    (x : (closedScheme P).left) :
    topologicalKrullDim (cycleComponent (closedScheme P).left x) ≤
      ((k : ℕ∞) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_cycleComponent]
  exact (Order.height_le_krullDim x).trans (by
    rw [← Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact smallSupport_scheme_dimension pres small)

end AlgebraicGeometry.ComplexSchemeLocus
