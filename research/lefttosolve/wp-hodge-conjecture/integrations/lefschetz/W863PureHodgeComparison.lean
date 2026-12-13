import W863HodgeBidegreeComparison

/-! Reduce the registered off-diagonal span inclusion to pure chart
representatives and their actual period comparison. Neither existence
of such representatives nor the de Rham comparison is proved here. -/
namespace W863PureHodgeComparison

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863RegisteredPeriodClass W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular W863TestSpan
open scoped ContDiff

variable {n d k : ℕ} {X : Set (HSpace n)}

/-- A pure representative with comparison on smooth supported cycles yields
a registered test class. No choice of a global ambient extension is input. -/
theorem mem_span_of_pure_comparison
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (a b : ℕ) (degree : a+b = 2*k) (off : a ≠ b)
    (u : Cohomology ℂ (TopCat.of X) (2*k))
    (β : Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ c, ContDiffOn ℝ ∞ (β c) c.U) (hc : Compatible β)
    (closed : ∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0)
    (weighted : ∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v)
    (compare : ∀ (form : AmbientForm (HSpace n) (2*k)), Extends β form →
      ∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c),
        IsSmoothChain c → ∀ hz : IsCycle c,
        cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
          (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) =
          period form c) :
    u ∈ testSpan hX k := by
  obtain ⟨form, hf, ht⟩ :=
    exists_test_extension hX hclosed β hs hc degree off closed weighted
  have heq : u = ofTest hX ht := by
    apply W863DonorPeriods.eq_of_eval_eq
    intro z
    obtain ⟨c, hx, sm, hz, hclass⟩ :=
      W863OrdinaryHodge.exists_smooth_representative hX (2*k) z
    rw [← hclass]
    exact (compare form hf c hx sm hz).trans (evaluate_chain hX ht c hx sm hz).symm
  exact Submodule.subset_span ⟨form, ht, heq⟩

/-- It suffices to compare each pure off-diagonal component of the right
total degree; the other component spaces are zero. No mixed representative
or simultaneous choice of ambient extensions is needed. -/
theorem off_span_le_of_pure_comparison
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
        ∀ (form : AmbientForm (HSpace n) (2*k)), Extends β form →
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
    exact mem_span_of_pure_comparison hX hclosed a b hd hab u β hs hc hcl hw hcmp
  · rw [hzero a b hd] at hm
    have he : u = 0 := (Submodule.mem_bot ℂ).mp hm
    rw [he]
    exact (testSpan hX k).zero_mem

end W863PureHodgeComparison
