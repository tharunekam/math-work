import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace BealCM.FiveFibre.IntegralTower

/-- Every prime above five is a unit in an actual local coefficient
ring whose residue field has characteristic five. -/
theorem prime_above_five_isUnit
    {R : Type*} [CommRing R] [IsLocalRing R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (p : ℕ) (prime : p.Prime) (bound : 5 < p) :
    IsUnit (p : R) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit (p : R)).mp
  intro zero
  have cast_zero : (p : IsLocalRing.ResidueField R) = 0 := by
    simpa only [map_natCast] using zero
  have divides : 5 ∣ p :=
    (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) 5 p).mp cast_zero
  have possibilities := prime.eq_one_or_self_of_dvd 5 divides
  omega

/-- The registered lower bound supplies both arithmetic conditions
for the actual odd-torsion specialization theorem. -/
theorem registered_prime_torsion_conditions
    {R : Type*} [CommRing R] [IsLocalRing R]
    [CharP (IsLocalRing.ResidueField R) 5]
    (p : ℕ) (prime : p.Prime) (bound : 113 ≤ p) :
    Odd p ∧ IsUnit (p : R) :=
  ⟨prime.odd_of_ne_two (by omega), prime_above_five_isUnit p prime (by omega)⟩

#print axioms prime_above_five_isUnit
#print axioms registered_prime_torsion_conditions

end BealCM.FiveFibre.IntegralTower
