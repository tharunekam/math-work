import W863DonorPeriods
import W863RegisteredSchemeHomology
import W863OrdinaryHodge

/-! The registered periods, expressed as evaluations of a unique ordinary
complex singular cohomology class. The Hodge filtration is a further condition. -/

namespace W863RegisteredPeriodClass

open CategoryTheory AlgebraicGeometry OMA.S_wp_hodge_conjecture AlgebraicTopology.Singular
open W863HomologyImage W863OrdinaryPeriods W863SingularClasses

variable {n d k : ℕ} {X : Set (HSpace n)} {form : AmbientForm (HSpace n) (2*k)}

/-- Complex singular cohomology representing the registered off-diagonal test. -/
noncomputable def ofTest (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k form) :
    Cohomology ℂ (TopCat.of X) (2*k) :=
  W863DonorPeriods.ofFunctional (TopCat.of X) (2*k) (ordinaryPeriod hX ht)

theorem evaluate (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k form)
    (z : rationalHomology (2*k) X) :
    cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) (ofTest hX ht)
      (qToCHomology (TopCat.of X) (2*k) z) = ordinaryPeriod hX ht z :=
  W863DonorPeriods.ofFunctional_apply _ _ _ _

theorem evaluate_chain (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k form)
    (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c) (hs : IsSmoothChain c) (hz : IsCycle c) :
    cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) (ofTest hX ht)
      (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) = period form c :=
  (evaluate hX ht _).trans (ordinaryPeriod_supportedClass hX ht c hx hs hz)

/-- The actual integrals on registered smooth cycles determine the class. -/
theorem existsUnique_on_smooth_cycles (hX : SmoothProj n d X) (ht : OffDiagonalTest X d k form) :
    ∃! a : Cohomology ℂ (TopCat.of X) (2*k),
      ∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c), IsSmoothChain c →
        ∀ hz : IsCycle c, cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) a
          (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) = period form c := by
  refine ⟨ofTest hX ht, evaluate_chain hX ht, ?_⟩
  intro a ha
  apply W863DonorPeriods.eq_of_eval_eq
  intro z
  obtain ⟨c, hx, hs, hz, hclass⟩ := W863OrdinaryHodge.exists_smooth_representative hX (2*k) z
  rw [← hclass]
  exact (ha c hx hs hz).trans (evaluate_chain hX ht c hx hs hz).symm

/-- The same functional on the actual scheme points, using its projective realization. -/
noncomputable def onScheme {B : Over (Spec (CommRingCat.of ℂ))}
    (e : ComplexPoint B ≃ₜ X) (hX : SmoothProj n d X)
    (ht : OffDiagonalTest X d k form) :
    Cohomology ℂ (TopCat.of (ComplexPoint B)) (2*k) :=
  W863DonorPeriods.ofFunctional _ _ ((ordinaryPeriod hX ht).comp
    (W863RegisteredSchemeHomology.transport (2*k) e).hom.hom)

theorem onScheme_evaluate {B : Over (Spec (CommRingCat.of ℂ))}
    (e : ComplexPoint B ≃ₜ X) (hX : SmoothProj n d X)
    (ht : OffDiagonalTest X d k form) (v : rationalHomology (2*k) (ComplexPoint B)) :
    cohomologyEquivDualHomology ℂ (TopCat.of (ComplexPoint B)) (2*k)
      (onScheme e hX ht) (qToCHomology _ (2*k) v) =
      ordinaryPeriod hX ht ((W863RegisteredSchemeHomology.transport (2*k) e).hom v) :=
  W863DonorPeriods.ofFunctional_apply _ _ _ _

end W863RegisteredPeriodClass
