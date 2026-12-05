import PrimeRuler

/-! A divisors-only characterization of odd primes suffices for the Erdős–Turán ruler. -/
namespace Ramsey552.PrimeRuler

/-- Euclid's lemma follows from the ordinary natural divisor test, using gcd multiplicativity. -/
theorem primeDivisor_of_divisors {p : Nat}
    (prime : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) : PrimeDivisor p := by
  have euclid (a b : Nat) (divides : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
    rcases prime (p.gcd a) (Nat.gcd_dvd_left p a) with one|eq
    · right
      have common := Nat.dvd_gcd (Nat.dvd_mul_right p b) divides
      rwa [Nat.gcd_mul_right,one,Nat.one_mul] at common
    · left
      simpa only [eq] using Nat.gcd_dvd_right p a
  intro x y h
  rw [←Int.dvd_natAbs,Int.natCast_dvd_natCast,Int.natAbs_mul] at h
  rcases euclid _ _ h with left|right
  · exact Or.inl (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr left))
  · exact Or.inr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr right))

def ofDivisors {k p : Nat} (big : 2<p) (region : k≤p)
    (prime : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) : CyclicRuler.Ruler k (2*p*k) :=
  ruler big (primeDivisor_of_divisors prime) region

#print axioms primeDivisor_of_divisors
#print axioms ofDivisors
end Ramsey552.PrimeRuler
