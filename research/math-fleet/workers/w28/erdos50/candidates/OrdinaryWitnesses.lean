import Mathlib

namespace MathFleet.W28.OrdinaryWitnesses

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

private theorem append_prime (d p : ℕ) (hc : d.Coprime p) (hp : p.Prime) :
    (d * p).totient = d.totient * (p - 1) := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp]

private theorem first_totient : Nat.totient 27874645 = 20905984 := by
  change Nat.totient (5 * 17 * 353 * 929) = _
  rw [append_prime (5 * 17 * 353) 929 (by decide) (by decide +kernel),
    append_prime (5 * 17) 353 (by decide) (by decide +kernel),
    append_prime 5 17 (by decide) (by decide +kernel),
    Nat.totient_prime (show Nat.Prime 5 by decide)] <;> norm_num

private theorem second_totient : Nat.totient 2330987557377365 = 1748240668033024 := by
  change Nat.totient (27874645 * 83623937) = _
  rw [append_prime 27874645 83623937 (by decide) (by decide +kernel),
    first_totient] <;> norm_num

/-- For two fresh prime factors, the unit-defect equation becomes a divisor
    equation over the integers. The coprimality assumptions enforce freshness. -/
theorem two_prime_extension (d p q : ℕ) (A : ℤ)
    (hA : A = 4 * (d.totient : ℤ)) (hd : A = 3 * (d : ℤ) + 1)
    (hp : p.Prime) (hq : q.Prime) (hcp : d.Coprime p) (hcq : (d*p).Coprime q) :
    4 * ((d*p*q).totient : ℤ) = 3 * (d : ℤ) * p * q + 1 ↔
      ((p : ℤ) - A) * ((q : ℤ) - A) = A^2 - A + 1 := by
  rw [append_prime (d*p) q hcq hq, append_prime d p hcp hp]
  simp only [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  have hd' : 3 * (d : ℤ) = 4 * (d.totient : ℤ) - 1 := by omega
  rw [hA, hd']
  constructor <;> intro h <;> linarith only [h]

/-- The two explicit solutions and the full prime-power factorizations of
    their common values. -/
theorem witness_packet :
    (4 * Nat.totient 27874645 = 3 * 27874645 + 1) ∧
    (4 * Nat.totient 27874645 = 2^18 * 11 * 29) ∧
    (4 * Nat.totient 2330987557377365 = 3 * 2330987557377365 + 1) ∧
    (4 * Nat.totient 2330987557377365 = 2^36 * 11^2 * 29^2) := by
  rw [first_totient, second_totient] <;> decide

end MathFleet.W28.OrdinaryWitnesses
