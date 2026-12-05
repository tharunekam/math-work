import Mathlib

namespace Fleet661

/-- Symmetric difference product for three supports is submultiplicative
at each individual prime slot, in exponent form. -/
theorem support_bit_triangle (a b c : Bool) :
    (if a = c then (0 : ℕ) else 1) ≤
      (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> decide

/-- A small nonnegative divisible integer is zero. Used with a squared
Gaussian gap and a squared retained ideal norm. -/
theorem small_nat_dvd_eq_zero (m n : ℕ) (h : m ∣ n) (hlt : n < m) :
    n = 0 := by
  by_contra hn
  exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)

end Fleet661
