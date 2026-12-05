import Mathlib.NumberTheory.Bertrand
import Cutoffs

namespace OMA.EricksonBoundary

/-- Four disjoint prime residue tests permit a five-point pigeonhole sieve. -/
def FourSmallPrimes (p a b c d : Nat) : Prop :=
  a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 5 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
  d < p ∧ 48*p^2 ≤ a*b*c*d

set_option maxRecDepth 8192 in
theorem four_small_primes {p : Nat} (hp : 29 ≤ p) :
    ∃ a b c d, FourSmallPrimes p a b c d := by
  by_cases first : p ≤ 44
  · refine ⟨13,17,19,23,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left first 2
      omega
  by_cases second : p ≤ 205
  · refine ⟨31,37,41,43,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left second 2
      omega
  by_cases third : p < 512
  · refine ⟨181,191,193,197,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left (show p ≤ 511 by omega) 2
      omega
  let n := (p-1)/16
  have hn : 31 ≤ n := by dsimp [n]; omega
  have low : 16*n < p := by dsimp [n]; omega
  have high : p ≤ 32*n := by dsimp [n]; omega
  obtain ⟨a,ha,hal,hau⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  obtain ⟨b,hb,hbl,hbu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by omega)
  obtain ⟨c,hc,hcl,hcu⟩ := Nat.exists_prime_lt_and_le_two_mul (4*n) (by omega)
  obtain ⟨d,hd,hdl,hdu⟩ := Nat.exists_prime_lt_and_le_two_mul (8*n) (by omega)
  refine ⟨a,b,c,d,ha,hb,hc,hd,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact Erickson.Cutoffs.four_product hn high hal.le hbl.le hcl.le hdl.le

#print axioms four_small_primes
end OMA.EricksonBoundary
