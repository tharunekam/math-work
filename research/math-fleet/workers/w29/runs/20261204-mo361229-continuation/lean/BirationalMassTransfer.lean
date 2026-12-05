module

public import PrincipalBoundaryMass
public import IndependentIntegerOpens

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.RealPointMass Filter Topology

/-- Removing a negligible principal boundary from an order-one ring
retains order one. Positive ambient mass supplies convergence of both
restricted positive sums. -/
theorem mass_one_on_open_of_negligible_boundary (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ)
    (hz : Tendsto (normalizedMass (A ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ha : Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (normalizedMass (Localization.Away a) d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := ha.sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_summable_of_positive_mass A d zero_lt_one ha] with t ht
  let I : Ideal A := Ideal.span {a}
  let j := fun m : MaximalSpectrum (A ⧸ I) => (ArithmeticCoefficientFibers.quotientClosedPointsEquiv A I m).1
  have hj : Function.Injective j := Subtype.val_injective.comp
    (ArithmeticCoefficientFibers.quotientClosedPointsEquiv A I).injective
  have hclosed : Summable (pointWeight (A ⧸ I) d t) := (ht.comp_injective hj).congr <| by
    intro m
    change (Nat.card (A ⧸ (j m).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (quotientPointResidue A I m).toEquiv]
    rfl
  have hpartition := (principal_boundary_partition A a d t hclosed (open_weight_le A a d t ht).1).2
  change normalizedMass A d t - normalizedMass (A ⧸ I) d t = normalizedMass (Localization.Away a) d t
  linarith

/-- An isomorphism of principal opens transports order one between two
models whenever the complementary boundary masses are negligible. Only
the receiving ring needs an explicit boundary summability hypothesis. -/
theorem mass_one_of_equiv_principal_opens {A B : Type} [CommRing A] [CommRing B]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] (a : A) (b : B)
    (e : Localization.Away a ≃+* Localization.Away b) (d : ℕ)
    (hA : Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hzA : Tendsto (normalizedMass (A ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsB : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (B ⧸ Ideal.span {b}) d t))
    (hzB : Tendsto (normalizedMass (B ⧸ Ideal.span {b}) d) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (normalizedMass B d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have ho := mass_one_on_open_of_negligible_boundary A a d hzA hA
  rw [normalizedMass_congr e d] at ho
  exact mass_one_of_negligible_boundary B b d hsB hzB ho

end ProfiniteDomain.TwoComponentMass
