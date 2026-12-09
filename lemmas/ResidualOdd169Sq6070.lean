import ResidualOddTableCases6070

/-!
A numerical divisor of the component at index 169 excludes all multiples
of 169 from the residual odd-exponent balance. The elementary prime-factor
lemma follows the argument in ResidualOddExponentSieve6070.
-/

namespace ResidualOddChains6070

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

theorem index_169_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬169 ∣ a := by
  intro hd
  have component : 4929910764223610387 ∣ 2^169+1 := by decide
  obtain ⟨p, hp, hpD, hm⟩ := prime_two_mod_three (n := 4929910764223610387) (by decide)
  have mem := seed_mem S ha hd pr supply hp (hpD.trans component)
  exact support_residue S ha hq avoid pr bal mem hm

theorem thirteen_powers_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {t : ℕ} (ht : 2 ≤ t) : ¬13^t ∣ a :=
  fun h => index_169_excluded S ha hq avoid pr supply bal ((pow_dvd_pow 13 ht).trans h)

end ResidualOddChains6070
