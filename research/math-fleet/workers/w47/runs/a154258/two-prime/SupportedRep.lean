module

public import Positive
public import Support

public section

namespace A154258.TwoPrime

/-- Every progression with at most two odd prime divisors in its modulus has infinitely
many A154258 representations. The witnesses need at most seven for their Fibonacci shift. -/
theorem infinite_represented {M u v : ℕ} (hM : 0 < M)
    (hpr : ∀ l, Nat.Prime l → l ∣ M → l = 2 ∨ l = u ∨ l = v) (r : ℕ) :
    Set.Infinite {n : ℕ | n ≡ r [MOD M] ∧ Rep n} := by
  obtain ⟨a,s,t,ha,hs,ht,ho,_,hr⟩ := supported hM hpr r
  exact infinite_of_coprime_shift hM.ne' ha hs ht ho hr

/-- The arithmetic statement in prime-power product form, allowing zero exponents
and repeated primes. -/
theorem infinite_prime_power_product (a b c p q r : ℕ) (hp : p.Prime) (hq : q.Prime) :
    Set.Infinite {n : ℕ | n ≡ r [MOD 2^a * p^b * q^c] ∧ Rep n} := by
  apply infinite_represented (M := 2^a * p^b * q^c) (u := p) (v := q) (Nat.mul_pos
    (Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) a) (pow_pos hp.pos b)) (pow_pos hq.pos c))
  intro l hl hd
  rcases hl.dvd_mul.mp hd with h | h
  · rcases hl.dvd_mul.mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow h)))

end A154258.TwoPrime

#print axioms A154258.TwoPrime.infinite_represented
#print axioms A154258.TwoPrime.infinite_prime_power_product
