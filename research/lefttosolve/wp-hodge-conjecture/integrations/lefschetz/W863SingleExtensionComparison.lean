import W863PureHodgeComparison

/-! One ambient extension suffices for pure representative comparison,
by chart-trace invariance on supported smooth chains. Geometric existence
and comparison are still hypotheses. -/
namespace W863SingleExtensionComparison

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863RegisteredPeriodClass W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular W863TestSpan
open scoped ContDiff

variable {n d k : ℕ} {X : Set (HSpace n)}

/-- A pure representative with comparison on smooth supported cycles yields
a registered test class. Comparison with one ambient extension suffices. -/
theorem mem_span_of_one_extension
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (a b : ℕ) (degree : a+b = 2*k) (off : a ≠ b)
    (u : Cohomology ℂ (TopCat.of X) (2*k))
    (β : Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ c, ContDiffOn ℝ ∞ (β c) c.U) (hc : Compatible β)
    (closed : ∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0)
    (weighted : ∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v)
    (compare : ∃ form : AmbientForm (HSpace n) (2*k), Extends β form ∧
      ∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c),
        IsSmoothChain c → ∀ hz : IsCycle c,
        cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
          (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) =
          period form c) :
    u ∈ testSpan hX k := by
  obtain ⟨form, hf, hcmp⟩ := compare
  apply W863PureHodgeComparison.mem_span_of_pure_comparison hX hclosed
    a b degree off u β hs hc closed weighted
  intro other ho c hx sm hz
  exact (hcmp c hx sm hz).trans
    (W863ChartTracePeriods.period_eq_of_chart hX (same_trace hf ho) c hx sm)

/-- It suffices to compare each pure off-diagonal component of the right
total degree; the other component spaces are zero. Only one extension comparison per class is needed. -/
theorem off_span_le_of_one_extension
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (Q : ℕ → ℕ → Submodule ℂ (Cohomology ℂ (TopCat.of X) (2*k)))
    (hzero : ∀ a b, a+b ≠ 2*k → Q a b = ⊥)
    (hrep : ∀ a b, a+b = 2*k → a ≠ b → ∀ u ∈ Q a b,
      ∃ β : Data d X → AmbientForm (HChartSpace d) (2*k),
        (∀ c, ContDiffOn ℝ ∞ (β c) c.U) ∧ Compatible β ∧
        (∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0) ∧
        (∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
          ∀ v : Fin (2*k) → HChartSpace d,
          β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v) ∧
        ∃ form : AmbientForm (HSpace n) (2*k), Extends β form ∧
          ∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c),
            IsSmoothChain c → ∀ hz : IsCycle c,
            cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
              (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) =
              period form c) :
    Submodule.span ℂ {u | ∃ a b : ℕ, a ≠ b ∧ u ∈ Q a b} ≤ testSpan hX k := by
  apply Submodule.span_le.mpr
  intro u hu
  obtain ⟨a, b, hab, hm⟩ := hu
  by_cases hd : a+b = 2*k
  · obtain ⟨β, hs, hc, hcl, hw, hcmp⟩ := hrep a b hd hab u hm
    exact mem_span_of_one_extension hX hclosed a b hd hab u β hs hc hcl hw hcmp
  · rw [hzero a b hd] at hm
    have he : u = 0 := (Submodule.mem_bot ℂ).mp hm
    rw [he]
    exact (testSpan hX k).zero_mem

end W863SingleExtensionComparison
