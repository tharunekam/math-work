import W863DoubleGeneratorComparison
import W863HodgeBidegreeComparison

/-! For the diagonal-type implication the Poincare/evaluation comparison
is needed only on the chosen off-diagonal cohomology generators.
No comparison on diagonal tests is required. The actual geometric
representatives, period comparison, bidegree rule and nondegeneracy
remain explicit hypotheses. -/
namespace W863GeneratorPairingComparison

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863ProjectiveAtlas W863LocalChartForms
open W863IntrinsicPeriod W863RegisteredPeriodClass W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular W863TestSpan
open scoped ContDiff

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem mem_diagonal_type_of_generator_pairing
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (z : rationalHomology (2*k) X) (hz : z ∈ diagonal hX k)
    (x : V) (P : ℕ → ℕ → Submodule ℂ V) (a0 b0 : ℕ)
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
                period form (C i))
    (B : V →ₗ[ℂ] (Cohomology ℂ (TopCat.of X) (2*k) →ₗ[ℂ] ℂ))
    (hinj : Function.Injective B)
    (htop : ∀ p q r s, ∀ v ∈ P p q, ∀ u ∈ Q r s,
      ¬ (p+r = d ∧ q+s = d) → B v u = 0)
    (hcompare : ∀ a b, a+b = 2*k → a ≠ b → ∀ u ∈ G a b,
      B x u = cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
        (qToCHomology (TopCat.of X) (2*k) z))
    (hdecomp : ∃ xD ∈ P a0 a0, ∃ xO ∈
      Submodule.span ℂ {v | ∃ p q : ℕ, p ≠ q ∧ v ∈ P p q}, x = xD + xO)
    (hsplit : ∀ u, ∃ uD ∈ Q b0 b0, ∃ uO ∈
      Submodule.span ℂ {w | ∃ r s : ℕ, r ≠ s ∧ w ∈ Q r s}, u = uD + uO) :
    x ∈ P a0 a0 := by
  let Off := Submodule.span ℂ {u | ∃ a b : ℕ, a ≠ b ∧ u ∈ Q a b}
  have hkill : Off ≤ LinearMap.ker (B x) := by
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨a, b, hab, hm⟩ := hu
    by_cases hd : a+b = 2*k
    · have hle : Submodule.span ℂ (G a b) ≤ LinearMap.ker (B x) := by
        apply Submodule.span_le.mpr
        intro v hv
        obtain ⟨β, hs, hc, hcl, hw, form, hf, hcmp⟩ := hrep a b hd hab v hv
        have ht : v ∈ testSpan hX k :=
          W863CycleGeneratorComparison.mem_span_of_cycle_generators
            hX hclosed a b hd hab v β hs hc hcl hw C inside smooth cycles hspan form hf hcmp
        exact LinearMap.mem_ker.mpr ((hcompare a b hd hab v hv).trans
          ((mem_diagonal_iff_annihilates_span hX k z).mp hz v ht))
      exact hle (hgen a b hd hab hm)
    · rw [hzero a b hd] at hm
      have he : u = 0 := (Submodule.mem_bot ℂ).mp hm
      rw [he]
      exact (LinearMap.ker (B x)).zero_mem
  obtain ⟨xD, hxD, xO, hxO, hx⟩ := hdecomp
  have hzeroO : xO = 0 := by
    refine W863HodgePairingDetection.detects_off_of_full_pairing
      (Submodule.span ℂ {v | ∃ p q : ℕ, p ≠ q ∧ v ∈ P p q})
      (Q b0 b0) Off B hinj hsplit ?_ xO hxO ?_
    · intro y hy u hu
      exact W863HodgeBidegreeOrthogonality.diagonal_right P Q d b0 B htop y hy u hu
    · intro u hu
      calc
        B xO u = B xD u + B xO u := by
          rw [W863HodgeBidegreeOrthogonality.diagonal_left P Q d a0 B htop xD hxD u hu, zero_add]
        _ = B x u := by rw [hx, map_add, LinearMap.add_apply]
        _ = 0 := LinearMap.mem_ker.mp (hkill hu)
  rw [hx, hzeroO, add_zero]
  exact hxD

end W863GeneratorPairingComparison
