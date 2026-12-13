import W863GeneratorHodgeComparison

/-! A pure representative need only be compared on a family of supported
smooth rational cycles whose complex homology classes span. The existence
of a spanning family and of the pure representatives remains explicit. -/
namespace W863CycleGeneratorComparison

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863RegisteredPeriodClass W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular W863TestSpan
open scoped ContDiff

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}

/-- Equality of evaluations on a complex spanning family determines a
complex singular cohomology class. -/
theorem eq_of_spanning_evaluations
    (S : ι → Homology ℂ (TopCat.of X) (2*k))
    (hspan : Submodule.span ℂ (Set.range S) = ⊤)
    (u v : Cohomology ℂ (TopCat.of X) (2*k))
    (he : ∀ i, cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u (S i) =
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) v (S i)) : u = v := by
  let e := cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k)
  let F := e u - e v
  have hle : Submodule.span ℂ (Set.range S) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro w ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change e u (S i) - e v (S i) = 0
    exact sub_eq_zero.mpr (he i)
  apply e.injective
  apply LinearMap.ext
  intro w
  have hw : w ∈ Submodule.span ℂ (Set.range S) := by
    rw [hspan]
    exact Submodule.mem_top
  have hz := LinearMap.mem_ker.mp (hle hw)
  change e u w - e v w = 0 at hz
  exact sub_eq_zero.mp hz

/-- Only periods on spanning cycles, not on every smooth supported cycle,
need to be compared with a single ambient extension. -/
theorem mem_span_of_cycle_generators
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (a b : ℕ) (degree : a+b = 2*k) (off : a ≠ b)
    (u : Cohomology ℂ (TopCat.of X) (2*k))
    (β : Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ c, ContDiffOn ℝ ∞ (β c) c.U) (hc : Compatible β)
    (closed : ∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0)
    (weighted : ∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v)
    (C : ι → Chain (2*k) (HSpace n))
    (inside : ∀ i, ChainIn X (C i)) (smooth : ∀ i, IsSmoothChain (C i))
    (cycles : ∀ i, IsCycle (C i))
    (hspan : Submodule.span ℂ (Set.range (fun i =>
      qToCHomology (TopCat.of X) (2*k)
        (supportedClass (2*k) X (C i) (inside i) (cycles i)))) = ⊤)
    (form : AmbientForm (HSpace n) (2*k)) (hf : Extends β form)
    (compare : ∀ i, cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
      (qToCHomology (TopCat.of X) (2*k)
        (supportedClass (2*k) X (C i) (inside i) (cycles i))) = period form (C i)) :
    u ∈ testSpan hX k := by
  obtain ⟨testForm, htExt, ht⟩ :=
    exists_test_extension hX hclosed β hs hc degree off closed weighted
  have heq : u = ofTest hX ht := by
    apply eq_of_spanning_evaluations _ hspan
    intro i
    exact (compare i).trans
      ((W863ChartTracePeriods.period_eq_of_chart hX (same_trace hf htExt)
        (C i) (inside i) (smooth i)).trans
        (evaluate_chain hX ht (C i) (inside i) (smooth i) (cycles i)).symm)
  exact Submodule.subset_span ⟨testForm, ht, heq⟩

end W863CycleGeneratorComparison
