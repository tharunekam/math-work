prelude
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

/-- A number whose decimal units digit is two cannot be a square. -/
theorem square_ne_decimal_two (m c : Nat) : m * m ≠ c * 10 + 2 := by
  intro eq
  have r := congrArg (fun n => n % 5) eq
  change (m * m) % 5 = (c * 10 + 2) % 5 at r
  rw [Nat.mul_mod] at r
  have hc : (c * 10 + 2) % 5 = 2 := by omega
  rw [hc] at r
  have bound := Nat.mod_lt m (by decide : 0 < 5)
  have opts : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases opts with h | h | h | h | h <;> rw [h] at r <;> omega

/-- A putative nontrivial perfect power with a terminal prime exponent two
would have to be a square, contradicting the actual last decimal digit. -/
theorem not_power_of_terminal_two (c m d : Nat) (hd : 2 ≤ d) (hdiv : d ∣ 2) :
    c * 10 + 2 ≠ m ^ d := by
  have le := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have eq : d = 2 := by omega
  rw [eq]
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using (square_ne_decimal_two m c).symm

end OeisA67599Research
