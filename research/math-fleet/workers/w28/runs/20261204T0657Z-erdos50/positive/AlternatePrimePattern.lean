import Std

namespace Erdos50Research.Positive

/-- Numerator of r(q*p*s) - r(q*a) over q*p*a*s, after factoring out φ(q).
The interpretation assumes p, s, a are admissible new primes. -/
theorem alternate_prime_numerator (p a s : Int) :
    a * (p - 1) * (s - 1) - p * s * (a - 1) =
      s * (p - a) - a * (p - 1) := by grind

/-- An odd competing prime stays a full integer unit away from the even target. -/
theorem odd_even_separation (k j : Int) :
    2 * k + 1 ≤ 2 * j - 1 ∨ 2 * j + 1 ≤ 2 * k + 1 := by omega

/-- Consecutive exact rational identities on the main spine would fix its next prime. -/
theorem rational_spine_step (q p : Int)
    (h : (q + 1) * (p - 1) = q * p + 1) : p = q + 2 := by grind

#print axioms alternate_prime_numerator
#print axioms odd_even_separation
#print axioms rational_spine_step

end Erdos50Research.Positive
