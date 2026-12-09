import Repeated41TailPrimeIndexOrderD20
import Repeated41PhysicalEscapeD20

/-! A lower bound for the number of ordinary primes beyond the physical cutoff. -/

namespace Repeated41PhysicalPrimeCountD20

open Repeated41Tail1913Structure Repeated41PhysicalEscapeD20
open Erdos1052.Support53791.Catalogue

/-- Select two different ordinary primes above one trillion per distinct prime divisor of the
half-exponent. All selected primes divide the same original binary component. -/
theorem twice_prime_factor_count {a : ℕ} {ordinary occurs : ℕ → Prop}
    (laws : Laws (a/2) ordinary) (law : SuccessorLaw occurs)
    (includeOrd : ∀ q, ordinary q → occurs q)
    (ha : a%4 = 2) (h20 : a%20 ≠ 10) (h28 : a%28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬ 3 ∣ a) :
    ∃ S : Finset ℕ, S.card = 2*(a/2).primeFactors.card ∧ ∀ p ∈ S,
      p.Prime ∧ ordinary p ∧ occurs p ∧ 10^12 < p ∧ p ∣ 4^(a/2)+1 ∧
      ∃ d ∈ (a/2).primeFactors, p ∣ 4^d+1 ∧
        orderOf (2 : ZMod p) = 4*d ∧ 12*d ∣ p-1 := by
  have indices (d : ℕ) (member : d ∈ (a/2).primeFactors) : d.Prime ∧ 2657 ≤ d ∧ d ∣ a/2 := by
    have hd := Nat.prime_of_mem_primeFactors member
    have cases := Repeated41TailTwoGapsD20.divisor_cases laws ha h20 h28 h64 h3
      (Nat.dvd_of_mem_primeFactors member) hd.two_le
    exact ⟨hd, by omega, Nat.dvd_of_mem_primeFactors member⟩
  obtain ⟨S, card, roots⟩ := Repeated41TailPrimeIndexOrderD20.ordinary_roots_per_index
    laws (a/2).primeFactors indices
  refine ⟨S, card, ?_⟩
  intro p member
  obtain ⟨hp, ne, _, d, mem, factor, ord, congr⟩ := roots p member
  obtain ⟨hd, large, divides⟩ := indices d mem
  obtain ⟨ho, occ, lp⟩ := large_root laws law includeOrd hd large divides hp ne factor
  have full := Repeated41TailOddMultiplier.lift factor divides laws.odd
  rw [Nat.pow_mul, show 2^2=4 by decide] at full
  exact ⟨hp, ho, occ, lp, full, d, mem, factor, ord, congr⟩

#print axioms twice_prime_factor_count
end Repeated41PhysicalPrimeCountD20
