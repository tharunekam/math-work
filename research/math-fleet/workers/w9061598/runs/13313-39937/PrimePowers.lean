import ElementaryWitnesses

namespace E1052Simultaneous

/-- If all prime divisors of a positive integer equal p, it is a power of p. -/
theorem power_of_unique_prime {p a : Nat} (hp : IsPrimeDivisor p) (ha : 0 < a)
    (only : ∀ q : Nat, IsPrimeDivisor q → q ∣ a → q = p) : ∃ k : Nat, a = p ^ k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a = 1
    · exact ⟨0, h1⟩
    obtain ⟨q, hq, hqa⟩ := exists_prime_divisor a (by omega)
    have hqp := only q hq hqa
    subst q
    obtain ⟨b, hab⟩ := hqa
    have hb : 0 < b := by
      by_cases h : b = 0
      · simp [hab, h] at ha
      · omega
    have lt : b < a := by
      rw [hab]
      calc b = 1 * b := (Nat.one_mul b).symm
           _ < p * b := Nat.mul_lt_mul_of_pos_right hp.1 hb
    have hba : b ∣ a := ⟨p, hab.trans (Nat.mul_comm _ _)⟩
    obtain ⟨k, hk⟩ := ih b lt hb (fun r hpr hrb => only r hpr (Nat.dvd_trans hrb hba))
    exact ⟨k+1, by rw [hab, hk, Nat.pow_succ, Nat.mul_comm]⟩

theorem two_primes_of_not_power {a : Nat} (ha : 1 < a)
    (hnot : ∀ p : Nat, IsPrimeDivisor p → ∀ k : Nat, a ≠ p ^ k) :
    ∃ p q : Nat, IsPrimeDivisor p ∧ IsPrimeDivisor q ∧ p ∣ a ∧ q ∣ a ∧ p ≠ q := by
  obtain ⟨p, hp, hpa⟩ := exists_prime_divisor a ha
  by_cases h : ∃ q : Nat, IsPrimeDivisor q ∧ q ∣ a ∧ p ≠ q
  · obtain ⟨q, hq, hqa, hpq⟩ := h
    exact ⟨p, q, hp, hq, hpa, hqa, hpq⟩
  · have only (q : Nat) (hq : IsPrimeDivisor q) (hqa : q ∣ a) : q = p := by
      by_cases eq : q = p
      · exact eq
      · exact (h ⟨q, hq, hqa, fun e => eq e.symm⟩).elim
    obtain ⟨k, hk⟩ := power_of_unique_prime hp (by omega) only
    exact (hnot p hp k hk).elim

#print axioms two_primes_of_not_power

end E1052Simultaneous
