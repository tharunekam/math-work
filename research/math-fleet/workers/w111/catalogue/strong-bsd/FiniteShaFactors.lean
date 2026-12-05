import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.Basic

namespace BSDConsequences

/-- If a nonzero leading value equals the BSD expression with independently
specified factors, the type supplying its Tate–Shafarevich factor is finite.
The regulator is a parameter, so no Mordell–Weil instance is required. -/
theorem finite_of_nonzero_leading_value
    {K : Type*} [DivisionSemiring K] {Sha : Type*}
    (period regulator sqrtDiscriminant : K) (tamagawa torsion : ℕ)
    {leading : K} (hleading : leading ≠ 0)
    (hformula : leading = period * regulator * (Nat.card Sha : K) * tamagawa /
      (sqrtDiscriminant * (torsion : K) ^ 2)) : Finite Sha := by
  apply Nat.finite_of_card_ne_zero
  intro hcard
  apply hleading
  rw [hformula]
  simp [hcard]

end BSDConsequences

#print axioms BSDConsequences.finite_of_nonzero_leading_value
