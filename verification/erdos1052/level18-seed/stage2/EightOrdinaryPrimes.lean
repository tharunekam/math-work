import FourOrdinarySeeds
import UnitarySeedExpansion

/-! Eight distinct ordinary primes from the four level-18 seeds and their children. -/

namespace EightOrdinaryPrimes

/-- At an odd multiple of 3·2¹⁸ in the exponent of the unique repeated odd prime 53,
four prime seeds and their children give eight distinct ordinary odd prime divisors of n. -/
theorem eight {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2*786432) = 786432) :
    ∃ support : List ℕ, support.Nodup ∧ support.length = 8 ∧
      ∀ p ∈ support, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∣ n := by
  obtain ⟨seeds, distinct, four, info⟩ := FourOrdinarySeeds.four h unique level
  obtain ⟨children, _, nodup, twice, ordinary, _, _⟩ :=
    UnitarySeedExpansion.level18_expand h unique level seeds distinct info
  exact ⟨seeds ++ children, nodup, by simpa only [four] using twice, ordinary⟩

end EightOrdinaryPrimes
