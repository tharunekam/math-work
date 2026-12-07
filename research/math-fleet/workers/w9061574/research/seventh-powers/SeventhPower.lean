import Mathlib

namespace Erdos203Work

/-- For an odd exponent greater than one, the proper divisor is `x + 1`. -/
theorem not_prime_odd_power_add_one (x q : ℕ) (hx : 1 < x)
    (hq : 1 < q) (hodd : Odd q) : ¬ (x ^ q + 1).Prime := by
  have hd : x + 1 ∣ x ^ q + 1 := by
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow x 1 hodd)
  have hlt : x < x ^ q := by
    simpa only [pow_one] using (Nat.pow_lt_pow_right hx hq)
  intro hp
  rcases hp.eq_one_or_self_of_dvd (x + 1) hd with h | h <;> omega

/-- A multiplier that is a qth power covers the full sublattice of exponent
pairs divisible by the same odd q > 1. Primality of q is unnecessary. -/
theorem odd_power_grid (y : ℕ) (hy : 2 ≤ y) (q : ℕ) (hq : 1 < q)
    (hodd : Odd q) (k l : ℕ) (hk : q ∣ k) (hl : q ∣ l) :
    ¬ (2 ^ k * 3 ^ l * y ^ q + 1).Prime := by
  obtain ⟨a, rfl⟩ := hk
  obtain ⟨b, rfl⟩ := hl
  let x := 2 ^ a * 3 ^ b * y
  have hx : 1 < x := by
    have hpos : 0 < (2 : ℕ) ^ a * 3 ^ b := by positivity
    calc
      1 < y := by omega
      _ = 1 * y := (one_mul y).symm
      _ ≤ x := Nat.mul_le_mul_right y hpos
  have he : 2 ^ (q * a) * 3 ^ (q * b) * y ^ q = x ^ q := by
    simp only [x, mul_pow, ← pow_mul]
    rw [Nat.mul_comm q a, Nat.mul_comm q b]
  rw [he]
  exact not_prime_odd_power_add_one x q hx hq hodd

/-- The seventh-power grid used by the thin-diagonal construction. -/
theorem seventh_grid (y : ℕ) (hy : 2 ≤ y) (k l : ℕ) (hk : 7 ∣ k) (hl : 7 ∣ l) :
    ¬ (2 ^ k * 3 ^ l * y ^ 7 + 1).Prime := by
  exact odd_power_grid y hy 7 (by decide) ⟨3, by decide⟩ k l hk hl

end Erdos203Work
