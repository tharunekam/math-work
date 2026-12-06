import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace A154258.SharedThree

open Nat

theorem fib_four_mod_three (n : ℕ) :
    fib (n+4) % 3 = (2 * (fib n % 3)) % 3 := by
  have h2 : fib (n+2) = fib n + fib (n+1) := Nat.fib_add_two
  have h3 : fib (n+3) = fib (n+1) + fib (n+2) := Nat.fib_add_two
  have h4 : fib (n+4) = fib (n+2) + fib (n+3) := Nat.fib_add_two
  omega

theorem fib_zero_mod_three (n : ℕ) : fib n % 3 = 0 ↔ n % 4 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    · have h := ih (n-4) (by omega)
      have step := fib_four_mod_three (n-4)
      rw [show n-4+4 = n by omega] at step
      omega

theorem square_mod_three (n : ℕ) : fib n ^ 2 % 3 = if n % 4 = 0 then 0 else 1 := by
  have h := fib_zero_mod_three n
  have r : fib n % 3 = 0 ∨ fib n % 3 = 1 ∨ fib n % 3 = 2 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases r with r | r | r
  · rw [r, if_pos (h.mp r)]
  · rw [r, if_neg (by omega)]
  · rw [r, if_neg (by omega)]

/-- Every prime in a representation on the common modulus-three sector is forced to be three. -/
theorem prime_equals_three {k b s t p : ℕ} (hp : p.Prime)
    (hs : s % 4 = 0) (hbt : b % 4 = 0 ↔ t % 4 = 0)
    (rep : fib (12*k) + fib b^2 = p + fib s + fib t^2) : p = 3 := by
  have hv := (fib_zero_mod_three (12*k)).mpr (by omega)
  have hz := (fib_zero_mod_three s).mpr hs
  have hsq : fib b^2 % 3 = fib t^2 % 3 := by
    rw [square_mod_three, square_mod_three]
    by_cases hb : b % 4 = 0
    · rw [if_pos hb, if_pos (hbt.mp hb)]
    · rw [if_neg hb, if_neg (fun ht => hb (hbt.mpr ht))]
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

#print axioms fib_four_mod_three
#print axioms fib_zero_mod_three
#print axioms square_mod_three
#print axioms prime_equals_three

end A154258.SharedThree
