import Mathlib

namespace Nagell164

/-- Every exponent at least three is divisible by four or by an odd prime. -/
theorem four_or_odd_prime (m : ℕ) (hm : 3 ≤ m) :
    4 ∣ m ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m := by
  by_cases h4 : 4 ∣ m
  · exact Or.inl h4
  right
  have extract (n : ℕ) (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) :
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    have hp2 : p ≠ 2 := fun e => ho (e ▸ hd)
    exact ⟨p, hp, hp.odd_of_ne_two hp2, hd⟩
  by_cases he : 2 ∣ m
  · obtain ⟨k, hk⟩ := he
    have hk2 : 2 ≤ k := by omega
    have hko : ¬ 2 ∣ k := by
      rintro ⟨t, ht⟩
      apply h4
      exact ⟨t, by omega⟩
    obtain ⟨p, hp, ho, hd⟩ := extract k hk2 hko
    have hkm : k ∣ m := by
      rw [hk]
      exact dvd_mul_left k 2
    exact ⟨p, hp, ho, hd.trans hkm⟩
  · exact extract m (by omega) he

end Nagell164
