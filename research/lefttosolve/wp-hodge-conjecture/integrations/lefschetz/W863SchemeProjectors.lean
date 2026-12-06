import W863PlaneTopology
import W863SchemeProjective

/-! Compare the registered Hermitian projectors with complex scheme points,
including pointwise evaluation of a projective presentation. -/

namespace W863SchemeProjectors

open AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863PlanePresentation

private abbrev Full (n : ℕ) := (⊤ : Submodule ℂ (Coordinates n))

private def topVector {n : ℕ} (u : {v : Coordinates n // v ≠ 0}) :
    NonzeroVectors (Full n) :=
  ⟨⟨u.val, trivial⟩, fun h => u.property (congrArg Subtype.val h)⟩

private theorem continuous_topVector (n : ℕ) : Continuous (topVector (n := n)) := by
  have h : Continuous (fun v : {z : Coordinates n // z ≠ 0} =>
      (⟨v.val, trivial⟩ : Full n)) :=
    continuous_subtype_val.subtype_mk (fun _ => trivial)
  exact h.subtype_mk (fun u => (topVector u).property)

private noncomputable def lineToProjector (n : ℕ) :
    Projectivization ℂ (Coordinates n) → projectivize (Full n) :=
  Projectivization.lift (fun a => vectorProjector (Full n) (topVector a)) (by
    intro a b r eqn
    apply vectorProjector_scale (Full n) (topVector a) (topVector b) r
    exact Subtype.ext eqn)

private theorem lineToProjector_bijective (n : ℕ) : Function.Bijective (lineToProjector n) := by
  constructor
  · intro p q
    induction p using Projectivization.ind with
    | h u hu =>
      induction q using Projectivization.ind with
      | h v hv =>
        intro same
        have h : projPt u = projPt v := congrArg Subtype.val same
        obtain ⟨c, _, hc⟩ := (projPt_eq_iff hu hv).mp h
        exact (Projectivization.mk_eq_mk_iff' ℂ u v hu hv).mpr
          ⟨c, funext fun i => (hc i).symm⟩
  · rintro ⟨x, z, _, hz, hx⟩
    exact ⟨Projectivization.mk ℂ z hz, Subtype.ext hx⟩

private theorem continuous_lineToProjector (n : ℕ) : Continuous (lineToProjector n) := by
  apply (isQuotientMap_quotient_mk' (s := projectivizationSetoid ℂ (Coordinates n))).continuous_iff.mpr
  exact (W863PlaneTopology.continuous_vectorProjector (Full n)).comp (continuous_topVector n)

private noncomputable def lines (n : ℕ) :
    Projectivization ℂ (Coordinates n) ≃ₜ projectivize (Full n) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (lineToProjector n) (lineToProjector_bijective n))
    (continuous_lineToProjector n)

abbrev Space (n : ℕ) :=
  ComplexPoint (CategoryTheory.Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))))

/-- The analytic complex points of the ambient scheme and all registered projectors. -/
noncomputable def homeomorph (n : ℕ) :
    Space n ≃ₜ projectivize (⊤ : Submodule ℂ (Coordinates n)) :=
  (projectivizationHomeomorphComplexPoint n).symm.trans (lines n)

@[simp] theorem homeomorph_vector {n : ℕ} (v : Coordinates n) (hv : v ≠ 0) :
    (homeomorph n (vectorToComplexPoint v hv)).val = projPt v := by
  have rep : (projectivizationHomeomorphComplexPoint n).symm (vectorToComplexPoint v hv) =
      Projectivization.mk ℂ v hv :=
    (congrArg (projectivizationHomeomorphComplexPoint n).symm
      (projectivizationHomeomorphComplexPoint_mk v hv).symm).trans
      ((projectivizationHomeomorphComplexPoint n).symm_apply_apply _)
  exact congrArg (fun p => (lines n p).val) rep

/-- The zero equations that present a registered set can be tested on homogeneous
representatives of the ambient complex scheme point. -/
theorem mem_iff_zero_coordinates {n : ℕ} {Y : Set (HSpace n)}
    (P : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (presentation : ∀ M, M ∈ Y ↔ ∃ v : Coordinates n, v ≠ 0 ∧ projPt v = M ∧
      ∀ f ∈ P, MvPolynomial.eval v f = 0) (x : Space n) :
    (homeomorph n x).val ∈ Y ↔ ∃ (v : Coordinates n) (hv : v ≠ 0),
      vectorToComplexPoint v hv = x ∧ ∀ f ∈ P, MvPolynomial.eval v f = 0 := by
  rw [presentation]
  constructor
  · rintro ⟨v, hv, hM, equations⟩
    refine ⟨v, hv, (homeomorph n).injective (Subtype.ext ?_), equations⟩
    exact (homeomorph_vector v hv).trans hM
  · rintro ⟨v, hv, rfl, equations⟩
    exact ⟨v, hv, (homeomorph_vector v hv).symm, equations⟩

end W863SchemeProjectors
