import W863HodgeBidegreeOrthogonality

/-! Assemble the conditional pairing comparison directly from the component
bidegree rule. The actual Hodge splitting, geometric pairing and period
comparison remain hypotheses. -/
namespace W863HodgeBidegreeComparison

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863HomologyImage
open W863SingularClasses AlgebraicTopology.Singular W863TestSpan

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {n d k : ℕ} {X : Set (HSpace n)}

theorem mem_diagonal_type_of_bidegree
    (hX : SmoothProj n d X) (z : rationalHomology (2*k) X)
    (hz : z ∈ diagonal hX k) (x : V)
    (P : ℕ → ℕ → Submodule ℂ V)
    (Q : ℕ → ℕ → Submodule ℂ (Cohomology ℂ (TopCat.of X) (2*k)))
    (a b : ℕ)
    (B : V →ₗ[ℂ] (Cohomology ℂ (TopCat.of X) (2*k) →ₗ[ℂ] ℂ))
    (hinj : Function.Injective B)
    (htop : ∀ p q r s, ∀ v ∈ P p q, ∀ u ∈ Q r s,
      ¬ (p+r = d ∧ q+s = d) → B v u = 0)
    (hOff : Submodule.span ℂ {u | ∃ r s : ℕ, r ≠ s ∧ u ∈ Q r s}
      ≤ testSpan hX k)
    (hcompare : ∀ u, B x u =
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
        (qToCHomology (TopCat.of X) (2*k) z))
    (hdecomp : ∃ xD ∈ P a a, ∃ xO ∈
      Submodule.span ℂ {v | ∃ p q : ℕ, p ≠ q ∧ v ∈ P p q}, x = xD + xO)
    (hsplit : ∀ u, ∃ uD ∈ Q b b, ∃ uO ∈
      Submodule.span ℂ {w | ∃ r s : ℕ, r ≠ s ∧ w ∈ Q r s}, u = uD + uO) :
    x ∈ P a a := by
  apply W863HodgePairingDetection.mem_diagonal_type_of_full_pairing
    hX z hz x (P a a)
    (Submodule.span ℂ {v | ∃ p q : ℕ, p ≠ q ∧ v ∈ P p q})
    (Q b b)
    (Submodule.span ℂ {u | ∃ r s : ℕ, r ≠ s ∧ u ∈ Q r s})
    B hinj hOff hcompare hdecomp hsplit
  · intro xD hxD u hu
    exact W863HodgeBidegreeOrthogonality.diagonal_left P Q d a B htop xD hxD u hu
  · intro xO hxO u hu
    exact W863HodgeBidegreeOrthogonality.diagonal_right P Q d b B htop xO hxO u hu

end W863HodgeBidegreeComparison
