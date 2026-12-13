import W863IntrinsicCohomology

/-! Conditional realization of a mixed intrinsic off-diagonal period as a
finite sum of registered singular cohomology classes. No harmonic or
de Rham comparison existence is assumed to have been proved. -/
namespace W863IntrinsicClassSum

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863IntrinsicDecomposition W863IntrinsicCohomology
open W863RegisteredPeriodClass W863SingularClasses W863HomologyImage
open AlgebraicTopology.Singular
open scoped ContDiff BigOperators

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}

/-- Every extension of the mixed intrinsic coefficients determines the same
actual singular cohomology class on smooth supported cycles; this class is a
finite sum of registered test classes. -/
theorem exists_tests_and_characterization
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (I : Finset ι) (a b : ι → ℕ)
    (β : ι → Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ i c, ContDiffOn ℝ ∞ (β i c) c.U)
    (hc : ∀ i, Compatible (β i))
    (degree : ∀ i, a i + b i = 2*k) (off : ∀ i, a i ≠ b i)
    (closed : ∀ i (c : Data d X) p, p ∈ c.U → extDeriv (β i c) p = 0)
    (weighted : ∀ i (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β i c p (fun t => z • v t) = (z^(a i) * (star z)^(b i)) * β i c p v)
    {form : AmbientForm (HSpace n) (2*k)}
    (hf : Extends (∑ i ∈ I, β i) form) :
    ∃ (A : ι → AmbientForm (HSpace n) (2*k))
      (ht : ∀ i, OffDiagonalTest X d k (A i)),
      (∀ i, Extends (β i) (A i)) ∧
      ∀ u : Cohomology ℂ (TopCat.of X) (2*k),
        (∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c),
          IsSmoothChain c → ∀ hz : IsCycle c,
          cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
            (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) =
            period form c) ↔ u = ∑ i ∈ I, ofTest hX (ht i) := by
  classical
  choose A hA hExt using (fun i => extend_compatible hX hclosed (β i) (hs i) (hc i))
  have hE : ∀ i, Extends (β i) (A i) := hExt
  have ht : ∀ i, OffDiagonalTest X d k (A i) := by
    intro i
    exact W863ChartClosedPullback.test_of_pullbacks hX (β i)
      (fun r => contDiff_infty.mp (hA i) r) (degree i) (off i)
      (hE i) (closed i) (weighted i)
  refine ⟨A, ht, hE, ?_⟩
  intro u
  constructor
  · intro compare
    apply eq_sum_of_evaluations hX I A ht u
    intro c hx sm hz
    exact (compare c hx sm hz).trans
      (intrinsic_sum hX I β A hE (fun i => contDiff_infty.mp (hA i) 1) hf c hx sm)
  · intro hu
    intro c hx sm hz
    rw [hu]
    exact (sum_evaluate_chain hX I A ht c hx sm hz).trans
      (intrinsic_sum hX I β A hE (fun i => contDiff_infty.mp (hA i) 1) hf c hx sm).symm

end W863IntrinsicClassSum
