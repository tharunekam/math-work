import FormalConjectures.ErdosProblems.«687»
import IntegerWitness59

namespace Fleet687.Exact59

theorem primeByDivisors_iff_natPrime (p : ℕ) : primeByDivisors p ↔ p.Prime := by
  simpa only [primeByDivisors, Nat.dvd_iff_mod_eq_zero] using
    (Nat.prime_def_lt' (p := p)).symm

theorem cover_117 : Green46.IsCoveredByResidues 59 117 := by
  obtain ⟨a, covers⟩ := lower_117_by_prime_divisors
  refine ⟨a, fun m hm => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, small, prime, hit⟩ := covers m lo hi
  exact ⟨p, small, (primeByDivisors_iff_natPrime p).mp prime, hit⟩

end Fleet687.Exact59

#print axioms Fleet687.Exact59.primeByDivisors_iff_natPrime
#print axioms Fleet687.Exact59.cover_117
