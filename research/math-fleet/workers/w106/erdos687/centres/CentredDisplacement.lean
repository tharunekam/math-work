import Std

/-! A two-sided sieve displacement when only one exceptional modulus remains.
For a primorial P take K=P/gcd(P,c), let q be an odd prime dividing K, and
put d=K/q. Each other prime factor of P divides exactly one of c and d.
The theorem then supplies a unit among c-d and c+d. -/

namespace Fleet687.Centred

private theorem displaced_pair {p c d : Int}
    (aligned : (p ∣ c ∧ ¬ p ∣ d) ∨ (p ∣ d ∧ ¬ p ∣ c)) :
    (¬ p ∣ c + d) ∧ (¬ p ∣ c - d) := by
  rcases aligned with ⟨hc, nd⟩ | ⟨hd, nc⟩
  · constructor
    · intro hit
      apply nd
      rw [show d = (c + d) - c by omega]
      exact Int.dvd_sub hit hc
    · intro hit
      apply nd
      rw [show d = c - (c - d) by omega]
      exact Int.dvd_sub hc hit
  · constructor
    · intro hit
      apply nc
      rw [show c = (c + d) - d by omega]
      exact Int.dvd_sub hit hd
    · intro hit
      apply nc
      rw [show c = (c - d) + d by omega]
      exact Int.dvd_add hit hd

/-- Every modulus other than q misses both sites. The last one can hit
at most one of the sites because it does not divide their difference. -/
theorem one_exception_two_sites (P : List Int) (c d q : Int)
    (other : ∀ p ∈ P, p ≠ q → (p ∣ c ∧ ¬ p ∣ d) ∨ (p ∣ d ∧ ¬ p ∣ c))
    (separate : ¬ q ∣ d + d) :
    (∀ p ∈ P, ¬ p ∣ c + d) ∨ (∀ p ∈ P, ¬ p ∣ c - d) := by
  by_cases hit : q ∣ c + d
  · right
    intro p hp
    by_cases h : p = q
    · subst p
      intro both
      apply separate
      rw [show d + d = (c+d) - (c-d) by omega]
      exact Int.dvd_sub hit both
    · exact (displaced_pair (other p hp h)).2
  · left
    intro p hp
    by_cases h : p = q
    · simpa only [h] using hit
    · exact (displaced_pair (other p hp h)).1

#print axioms one_exception_two_sites

end Fleet687.Centred
