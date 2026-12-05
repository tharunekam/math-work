import MonicModelSummability
import LocalizedClosedPoints

namespace ProfiniteDomain.ArithmeticGlobalMass

open ProfiniteDomain.Decomposition

/-- Restriction to a principal open removes closed points and preserves the
residue fields of those retained, so it preserves summability of the series. -/
theorem summable_on_principal_open_of_summable (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (d : ℕ) (t : ℝ) (x : A) (h : Summable (pointWeight A d t)) :
    Summable (pointWeight (Localization.Away x) d t) := by
  let e := closedPointsLocalizedEquiv A x
  have hi : Function.Injective (fun m => (e m).1) := Subtype.val_injective.comp e.injective
  apply (h.comp_injective hi).congr
  intro m
  change (Nat.card (A ⧸ (e m).1.1) : ℝ) ^ (-((d : ℝ) + 1 + t)) =
    (Nat.card (Localization.Away x ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))
  rw [Nat.card_congr (localizedResidueEquiv A x m).toEquiv]

/-- Every principal open of a localized arithmetic monic model has an
absolutely convergent closed-point series at every exponent greater than d+1. -/
theorem localized_monic_principal_open_summable (K : Type) [Field K] [NumberField K] (s : ℤ)
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : NumberField.RingOfIntegers K))))
    (hQ : Q.Monic) (t : ℝ) (ht : 0 < t) (x : AdjoinRoot Q) :
    Summable (pointWeight (Localization.Away x) d t) := by
  letI : @Algebra.FiniteType ℤ (AdjoinRoot Q) _ _ (Ring.toIntAlgebra _) :=
    PointBounds.number_ring_monic_adjoinRoot_int_finiteType K s d Q hQ
  exact summable_on_principal_open_of_summable (AdjoinRoot Q) d t x
    (localized_monic_model_summable K s d Q hQ t ht)

end ProfiniteDomain.ArithmeticGlobalMass
