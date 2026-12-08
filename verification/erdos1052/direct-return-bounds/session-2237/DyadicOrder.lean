module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
public import Init.Data.Int.Pow
public import Init.RCases

public section

namespace DyadicOrder

private theorem power_return {m x r : Nat} (hm : 1 < m) (h : x ^ r % m = 1)
    (s : Nat) : x ^ (r * s) % m = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod (x ^ r) s m, h, Nat.one_pow, Nat.mod_eq_of_lt hm]

private theorem odd_excluded {m x a s : Nat} (hm : 1 < m)
    (hperiod : x ^ (2 * a) % m = 1) (hhalf : x ^ a % m ≠ 1) :
    x ^ (2 * s + 1) % m ≠ 1 := by
  intro h
  have hit := power_return hm h a
  have hex : (2 * s + 1) * a = (2 * a) * s + a := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm s a]
  rw [hex, Nat.pow_add, Nat.mul_mod, power_return hm hperiod s, Nat.one_mul,
    Nat.mod_mod] at hit
  exact hhalf hit

private theorem square_power (x k : Nat) : (x ^ 2) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by
  rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]

/-- If the half of a power-of-two period does not return to one, then
no positive smaller exponent returns to one. The modulus may be composite. -/
theorem no_early_return {m x k t : Nat} (hm : 1 < m)
    (hperiod : x ^ (2 ^ (k + 1)) % m = 1) (hhalf : x ^ (2 ^ k) % m ≠ 1)
    (ht : 0 < t) (hlt : t < 2 ^ (k + 1)) : x ^ t % m ≠ 1 := by
  induction k generalizing x t with
  | zero =>
    change t < 2 at hlt
    have he : t = 1 := by omega
    simpa only [he, Nat.pow_zero] using hhalf
  | succ k ih =>
    have hsplit := Nat.div_add_mod t 2
    have hdouble : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rcases Nat.mod_two_eq_zero_or_one t with heven | hodd
    · have he : t = 2 * (t / 2) := by omega
      have hs : 0 < t / 2 := by omega
      have hslt : t / 2 < 2 ^ (k + 1) := by
        rw [hdouble] at hlt
        omega
      have hp : (x ^ 2) ^ (2 ^ (k + 1)) % m = 1 := by
        simpa only [square_power] using hperiod
      have hh : (x ^ 2) ^ (2 ^ k) % m ≠ 1 := by
        simpa only [square_power] using hhalf
      intro hit
      apply ih hp hh hs hslt
      rw [← Nat.pow_mul, ← he]
      exact hit
    · have he : t = 2 * (t / 2) + 1 := by omega
      have hp : x ^ (2 * 2 ^ (k + 1)) % m = 1 := by rwa [← hdouble]
      rw [he]
      exact odd_excluded hm hp hhalf

end DyadicOrder
