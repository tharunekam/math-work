import W863CycleGeneratorComparison

/-! Combine generators of pure cohomology components with a single spanning
family of supported smooth rational homology cycles. All geometric inputs
remain explicit; no comparison on arbitrary classes or cycles is assumed. -/
namespace W863DoubleGeneratorComparison

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863RegisteredPeriodClass W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular W863TestSpan
open scoped ContDiff

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}

theorem off_span_le_of_double_generators
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (Q : ℕ → ℕ → Submodule ℂ (Cohomology ℂ (TopCat.of X) (2*k)))
    (G : ℕ → ℕ → Set (Cohomology ℂ (TopCat.of X) (2*k)))
    (hgen : ∀ a b, a+b = 2*k → a ≠ b → Q a b ≤ Submodule.span ℂ (G a b))
    (hzero : ∀ a b, a+b ≠ 2*k → Q a b = ⊥)
    (C : ι → Chain (2*k) (HSpace n))
    (inside : ∀ i, ChainIn X (C i)) (smooth : ∀ i, IsSmoothChain (C i))
    (cycles : ∀ i, IsCycle (C i))
    (hspan : Submodule.span ℂ (Set.range (fun i =>
      qToCHomology (TopCat.of X) (2*k)
        (supportedClass (2*k) X (C i) (inside i) (cycles i)))) = ⊤)
    (hrep : ∀ a b, a+b = 2*k → a ≠ b → ∀ u ∈ G a b,
      ∃ β : Data d X → AmbientForm (HChartSpace d) (2*k),
        (∀ c, ContDiffOn ℝ ∞ (β c) c.U) ∧ Compatible β ∧
        (∀ (c : Data d X) p, p ∈ c.U → extDeriv (β c) p = 0) ∧
        (∀ (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
          ∀ v : Fin (2*k) → HChartSpace d,
          β c p (fun i => z • v i) = (z^a * (star z)^b) * β c p v) ∧
        ∃ form : AmbientForm (HSpace n) (2*k), Extends β form ∧
          ∀ i, cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
            (qToCHomology (TopCat.of X) (2*k)
              (supportedClass (2*k) X (C i) (inside i) (cycles i))) =
                period form (C i)) :
    Submodule.span ℂ {u | ∃ a b : ℕ, a ≠ b ∧ u ∈ Q a b} ≤ testSpan hX k := by
  apply Submodule.span_le.mpr
  intro u hu
  obtain ⟨a, b, hab, hm⟩ := hu
  by_cases hd : a+b = 2*k
  · have hle : Submodule.span ℂ (G a b) ≤ testSpan hX k := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨β, hs, hc, hcl, hw, form, hf, hcmp⟩ := hrep a b hd hab v hv
      exact W863CycleGeneratorComparison.mem_span_of_cycle_generators
        hX hclosed a b hd hab v β hs hc hcl hw C inside smooth cycles hspan form hf hcmp
    exact hle (hgen a b hd hab hm)
  · rw [hzero a b hd] at hm
    have he : u = 0 := (Submodule.mem_bot ℂ).mp hm
    rw [he]
    exact (testSpan hX k).zero_mem

end W863DoubleGeneratorComparison
