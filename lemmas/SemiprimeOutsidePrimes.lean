import SmallerRootPrime
import LargerRootPrime
import SemiprimeResidues

/-!
# Distinct prime divisors of the two half-successors

This implication applies to a factorization of the level-19 cofactor satisfying
the stated residue, square-divisibility and common-prime conditions.
-/

namespace Repeated257.SemiprimeOutsidePrimes

-- Use the natural-power instance in the imported Init certificates.
local infixr:80 " ^ₙ " => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

/-- The six excluded values in the semiprime case. -/
def Outside (r p q : Nat) : Prop :=
  r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 257 ∧ r ≠ p ∧ r ≠ q

private theorem divides_half {p q n : Nat} (h : 2 * p * q = n + 1) : p ∣ (n + 1) / 2 := by
  rw [← h, Nat.mul_assoc, Nat.mul_div_cancel_left (p * q) (by decide : 0 < 2)]
  exact Nat.dvd_mul_right p q

private theorem root_residues {r : Nat} (h : r % 1048576 = 1) :
    r % 4 = 1 ∧ r % 2 = 1 := by
  have hd := Nat.mod_add_div r 1048576
  omega

private theorem root_lower_bound {r : Nat} (hr : 1 < r) (h : r % 1048576 = 1) :
    3 ≤ r := by
  have hd := Nat.mod_add_div r 1048576
  omega

/-- Each half-successor has a prime divisor outside the six listed values,
and the two divisors are distinct. -/
theorem level19_two_outside_primes {p q : Nat}
    (hp : 1 < p) (hlt : p < q)
    (hpcong : p % 1048576 = 1) (hqcong : q % 1048576 = 1)
    (h : 2 * p * q = 257 ^ₙ (2 ^ₙ 19 : Nat) + 1)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (simple : ¬p ^ 2 ∣ (q + 1) / 2)
    (only257 : ∀ r : Nat, r.Prime → r % 2 = 1 → r ∣ p + 1 → r ∣ q + 1 → r = 257) :
    ∃ s t : Nat, s.Prime ∧ t.Prime ∧ s ∣ (p + 1) / 2 ∧ t ∣ (q + 1) / 2 ∧
      s ≠ t ∧ Outside s p q ∧ Outside t p q := by
  obtain ⟨hc, hp5, hq5⟩ := SemiprimeResidues.level19_coprime_and_five_excluded h
    (root_residues hpcong).1 (root_residues hqcong).2 (fun r hr => only257 r (Nat.prime_def.mpr hr))
  have hd := divides_half (p := p) (q := q) (n := 257 ^ₙ (2 ^ₙ 19 : Nat)) h
  obtain ⟨s, hs, hsp, hs2, hs3, hs5, hs257, hltp⟩ :=
    SmallerRootPrime.smaller_prime_outside_exceptional_set hp hpcong hd hp3 hp5
  obtain ⟨t, ht, htq, ht2, ht3, ht5, htp, ht257, hltq⟩ :=
    LargerRootPrime.larger_prime_outside_exceptional_set (root_lower_bound hp hpcong)
      (Nat.lt_trans hp hlt) hqcong h simple hp3 hq3 hq5
  refine ⟨s, t, hs, ht, hsp, htq, ?_, ?_, ?_⟩
  · intro heq
    exact hs.ne_one (Nat.gcd_eq_one_iff.mp hc.gcd_eq_one s hsp (heq ▸ htq))
  · exact ⟨hs2, hs3, hs5, hs257, Nat.ne_of_lt hltp, Nat.ne_of_lt (Nat.lt_trans hltp hlt)⟩
  · exact ⟨ht2, ht3, ht5, ht257, htp, Nat.ne_of_lt hltq⟩

end Repeated257.SemiprimeOutsidePrimes
