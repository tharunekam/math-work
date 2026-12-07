import Init

/-! # Distinct primes forced by the two valuation-six layers -/

namespace E1052Simultaneous

def firstCofactor : Nat := (13313 ^ 64 + 1) / 2

def secondCofactor : Nat := (39937 ^ 64 + 1) / 2

/-- The seeds for the earlier repeated primes, together with the known small primes. -/
def earlierSeeds : Nat := 2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1)

theorem first_odd_layer : 2 * firstCofactor = 13313 ^ 64 + 1 := by decide +kernel

theorem second_odd_layer : 2 * secondCofactor = 39937 ^ 64 + 1 := by decide +kernel

theorem cofactor_coprime : Nat.gcd firstCofactor secondCofactor = 1 := by decide +kernel

theorem first_coprime_earlier : Nat.gcd firstCofactor earlierSeeds = 1 := by decide +kernel

theorem second_coprime_earlier : Nat.gcd secondCofactor earlierSeeds = 1 := by decide +kernel

#print axioms cofactor_coprime
#print axioms first_coprime_earlier
#print axioms second_coprime_earlier

end E1052Simultaneous
