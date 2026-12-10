import DensityResidueCount
import DensityForbiddenPrime
import DensityPeriodic

namespace BinaryCofactorDensity

/-- The previously established divisor condition on a binary half-exponent. -/
def allowedDivisors (x : Nat) : Prop := ∀ d : Nat, d ∣ x → d%8 = 1 ∨ d%8 = 3

theorem forbidden_coprime {x p : Nat} (hx : allowedDivisors x)
    (prime : primeByDivisors p) (bad : forbiddenResidue p) : p.Coprime x := by
  rcases prime.2 (p.gcd x) (Nat.gcd_dvd_left p x) with hg | hg
  · exact hg
  · have div := Nat.gcd_dvd_right p x
    rw [hg] at div
    obtain good := hx p div
    unfold forbiddenResidue at bad
    omega

theorem permitted_periodic (m x : Nat) : inClass false m (x+8*m) = inClass false m x := by
  unfold inClass classHit
  simp [Nat.add_mod]

/-- For a fixed odd modulus the exact reduced-residue count bounds the
prefix count of any admissible family coprime to that modulus. -/
theorem admissible_period_bound (marked : Nat → Bool) (m X : Nat) (odd : m%2=1)
    (allowed : ∀ x, marked x = true → allowedDivisors x)
    (units : ∀ x, marked x = true → m.Coprime x) :
    ((List.range X).filter marked).length ≤ (2*coprimeCount m)*(X/(8*m)+1) := by
  apply periodic_survivor_bound (inClass false m) marked (8*m) (2*coprimeCount m) X
  · omega
  · exact permitted_periodic m
  · rw [Nat.mul_comm 8 m]
    exact class_list_length false m odd
  · intro x hx
    have hg := (units x hx).gcd_eq_one
    have good := allowed x hx x (Nat.dvd_refl x)
    simp [inClass,classHit,hg,good]

#print axioms forbidden_coprime
#print axioms admissible_period_bound

end BinaryCofactorDensity
