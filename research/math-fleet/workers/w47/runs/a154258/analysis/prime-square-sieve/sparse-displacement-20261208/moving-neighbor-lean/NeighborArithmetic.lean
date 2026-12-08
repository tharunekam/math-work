import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A154258.NeighborArithmetic

theorem fibonacci_parity_period (n : ℕ) : Nat.fib (n + 3) % 2 = Nat.fib n % 2 := by
  have a := Nat.fib_add_two (n := n)
  have b := Nat.fib_add_two (n := n + 1)
  change Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) at b
  omega

theorem parity_classes (k : ℕ) :
    Nat.fib (3*k) % 2 = 0 ∧ Nat.fib (3*k+1) % 2 = 1 ∧ Nat.fib (3*k+2) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h₀ : 3*(k+1) = 3*k+3 := by omega
    have h₁ : 3*(k+1)+1 = (3*k+1)+3 := by omega
    have h₂ : 3*(k+1)+2 = (3*k+2)+3 := by omega
    rw [h₁, h₂, h₀, fibonacci_parity_period (3*k), fibonacci_parity_period (3*k+1),
      fibonacci_parity_period (3*k+2)]
    exact ih

/-- The same-parity indices surrounding a class-one ordinary index have exactly equal gaps. -/
theorem ordinary_equal_gaps (n : ℕ) :
    Nat.fib (n+2) - Nat.fib n = Nat.fib (n+1) ∧
      Nat.fib (n+3) - Nat.fib (n+2) = Nat.fib (n+1) := by
  have a := Nat.fib_add_two (n := n)
  have b := Nat.fib_add_two (n := n+1)
  change Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) at b
  omega

theorem square_tie_defect (n : ℕ) :
    Nat.fib n ^ 2 + Nat.fib (n+3)^2 =
      2 * Nat.fib (n+2)^2 + 2 * Nat.fib (n+1)^2 := by
  have h : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  rw [h, Nat.fib_add_two (n := n)]
  ring

theorem ordinary_one_two_defect (n : ℕ) :
    Nat.fib n + Nat.fib (n+3) = 2 * Nat.fib (n+1) + 2 * Nat.fib n := by
  have a := Nat.fib_add_two (n := n)
  have b : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  omega

theorem ordinary_three_three_defect (n : ℕ) :
    Nat.fib n + Nat.fib (n+6) = 2 * Nat.fib (n+3) + 4 * Nat.fib (n+2) := by
  have a : Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1) := Nat.fib_add_two
  have b : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
  have c : Nat.fib (n+4) = Nat.fib (n+2) + Nat.fib (n+3) := Nat.fib_add_two
  have d : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two
  have e : Nat.fib (n+6) = Nat.fib (n+4) + Nat.fib (n+5) := Nat.fib_add_two
  omega

theorem squares_strictly_bias_the_lower_gap {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxz : x < z) (hc : 2*y ≤ x+z) : 2*y^2 < x^2+z^2 := by
  have hz : 0 ≤ z := by omega
  have h₁ := sq_pos_of_pos (show 0 < z-x by omega)
  have h₂ := mul_nonneg (show 0 ≤ x+z-2*y by omega) (show 0 ≤ x+z+2*y by omega)
  nlinarith only [h₁,h₂]

/-- Cancelling the common large summand transfers a wheel congruence to an original residual. -/
theorem existing_divisor_excludes_competitor {m L k h e r q : ℕ}
    (original : r + L + Nat.fib h ^ e = m^2 + L + Nat.fib k ^ e)
    (localClass : m^2 + Nat.fib k ^ e ≡ Nat.fib h ^ e [MOD q])
    (nontrivial : 1 < q) (proper : q < r) : ¬ r.Prime := by
  have eqn : r + Nat.fib h ^ e = m^2 + Nat.fib k ^ e := by omega
  have congruence : r + Nat.fib h ^ e ≡ 0 + Nat.fib h ^ e [MOD q] := by
    simpa only [eqn, zero_add] using localClass
  have divides : q ∣ r := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_right_cancel' (Nat.fib h ^ e) congruence)
  intro prime
  rcases prime.eq_one_or_self_of_dvd q divides with v|v <;> omega

end A154258.NeighborArithmetic
