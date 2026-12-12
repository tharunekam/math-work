import W863IntrinsicDecomposition
import W863RegisteredPeriodClass

/-! Candidate: compare a finite sum of registered test classes with a proposed
intrinsic cohomology class by evaluation on smooth supported cycles.
No existence of harmonic representatives or de Rham comparison is asserted. -/
namespace W863IntrinsicCohomology

open OMA.S_wp_hodge_conjecture W863RegisteredPeriodClass W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular
open scoped BigOperators

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}

/-- The finite sum of actual registered singular cohomology classes evaluates
as the sum of the corresponding integrals. -/
theorem sum_evaluate_chain (hX : SmoothProj n d X) (I : Finset ι)
    (A : ι → AmbientForm (HSpace n) (2*k))
    (ht : ∀ i, OffDiagonalTest X d k (A i))
    (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c)
    (hs : IsSmoothChain c) (hz : IsCycle c) :
    cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k)
      (∑ i ∈ I, ofTest hX (ht i))
      (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) =
      ∑ i ∈ I, period (A i) c := by
  classical
  let q : Homology ℚ (TopCat.of X) (2*k) := supportedClass (2*k) X c hx hz
  let v : Homology ℂ (TopCat.of X) (2*k) := qToCHomology (TopCat.of X) (2*k) q
  change cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k)
    (∑ i ∈ I, ofTest hX (ht i)) v = ∑ i ∈ I, period (A i) c
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _hi
  exact evaluate_chain hX (ht i) c hx hs hz

/-- Equality on smooth rational cycles identifies the proposed comparison
class with the finite sum, using the accepted smooth representative theorem. -/
theorem eq_sum_of_evaluations (hX : SmoothProj n d X) (I : Finset ι)
    (A : ι → AmbientForm (HSpace n) (2*k))
    (ht : ∀ i, OffDiagonalTest X d k (A i))
    (a : Cohomology ℂ (TopCat.of X) (2*k))
    (compare : ∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c),
      IsSmoothChain c → ∀ hz : IsCycle c,
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) a
        (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) =
        ∑ i ∈ I, period (A i) c) :
    a = ∑ i ∈ I, ofTest hX (ht i) := by
  apply W863DonorPeriods.eq_of_eval_eq
  intro z
  obtain ⟨c, hx, hs, hz, hclass⟩ :=
    W863OrdinaryHodge.exists_smooth_representative hX (2*k) z
  rw [← hclass]
  exact (compare c hx hs hz).trans (sum_evaluate_chain hX I A ht c hx hs hz).symm

end W863IntrinsicCohomology
