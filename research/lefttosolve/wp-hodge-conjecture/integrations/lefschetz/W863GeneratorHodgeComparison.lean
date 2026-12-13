import W863SingleExtensionComparison

/-! It suffices to produce intrinsic representatives on a generating set
of each pure off-diagonal component, rather than for every element.
All geometric hypotheses remain explicit. -/
namespace W863GeneratorHodgeComparison

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863RegisteredPeriodClass W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular W863TestSpan
open scoped ContDiff

variable {n d k : ℕ} {X : Set (HSpace n)}

theorem off_span_le_of_generators
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (Q : ℕ → ℕ → Submodule ℂ (Cohomology ℂ (TopCat.of X) (2*k)))
    (G : ℕ → ℕ → Set (Cohomology ℂ (TopCat.of X) (2*k)))
    (hgen : ∀ a b, a+b = 2*k → a ≠ b → Q a b ≤ Submodule.span ℂ (G a b))
    (hzero : ∀ a b, a+b ≠ 2*k → Q a b = ⊥)
    (hrep : ∀ a b, a+b = 2*k → a ≠ b → ∀ u ∈ G a b,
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
  · have hle : Submodule.span ℂ (G a b) ≤ testSpan hX k := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨β, hs, hc, hcl, hw, hcmp⟩ := hrep a b hd hab v hv
      exact W863SingleExtensionComparison.mem_span_of_one_extension
        hX hclosed a b hd hab v β hs hc hcl hw hcmp
    exact hle (hgen a b hd hab hm)
  · rw [hzero a b hd] at hm
    have he : u = 0 := (Submodule.mem_bot ℂ).mp hm
    rw [he]
    exact (testSpan hX k).zero_mem

end W863GeneratorHodgeComparison
