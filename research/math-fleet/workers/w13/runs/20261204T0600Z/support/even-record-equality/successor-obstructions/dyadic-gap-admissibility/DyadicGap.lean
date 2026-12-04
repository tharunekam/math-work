module
public import Mathlib.Tactic
@[expose] public section
namespace W13DyadicGap

/-- Elementary growth for the large h cases; h is an offset starting at 0. -/
theorem h_growth (h : ℕ) : (h+7)^2 ≤ 64*2^h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hs : (h+1+7)^2 ≤ 2*(h+7)^2 := by nlinarith
    calc
      (h+1+7)^2 ≤ 2*(h+7)^2 := hs
      _ ≤ 2*(64*2^h) := Nat.mul_le_mul_left 2 ih
      _ = 64*2^(h+1) := by rw [pow_succ]; ring

theorem h_growth_all (h : ℕ) : (h+6)^2 ≤ 16*(2^(h+1)+1) := by
  cases h with
  | zero => norm_num
  | succ h =>
    calc
      (h+1+6)^2 = (h+7)^2 := by ring
      _ ≤ 64*2^h := h_growth h
      _ ≤ 16*(2^(h+1+1)+1) := by rw [pow_succ, pow_succ]; omega

/-- With actual parameters t=T+3 and h=H+1, this is the square bridge
used for a special odd multiple of the dyadic attaining gap. -/
theorem dyadic_square_bridge (T H : ℕ) :
    (T+H+6)^2 ≤ 16*4^T*(2^(H+1)+1) := by
  induction T with
  | zero => simpa using h_growth_all H
  | succ T ih =>
    have hs : (T+1+H+6)^2 ≤ 4*(T+H+6)^2 := by nlinarith
    calc
      (T+1+H+6)^2 ≤ 4*(T+H+6)^2 := hs
      _ ≤ 4*(16*4^T*(2^(H+1)+1)) := Nat.mul_le_mul_left 4 ih
      _ = 16*4^(T+1)*(2^(H+1)+1) := by rw [pow_succ]; ring

/-- Natural-number bridge for b>=8, with b=B+8. -/
theorem log_square_bridge (B : ℕ) : (B+11)^2 ≤ 256*2^B := by
  induction B with
  | zero => norm_num
  | succ B ih =>
    have hs : (B+1+11)^2 ≤ 2*(B+11)^2 := by nlinarith
    calc
      (B+1+11)^2 ≤ 2*(B+11)^2 := hs
      _ ≤ 2*(256*2^B) := Nat.mul_le_mul_left 2 ih
      _ = 256*2^(B+1) := by rw [pow_succ]; ring

/-- Numerical budget with squared estimates, so no real square roots are
required by the finite arithmetic bridge. The divisor bound is an input. -/
theorem squared_budget {c k u v : ℕ}
    (hc : 16*c^2 ≤ k^2*u) (hv : v^2 ≤ 4*u) :
    2*c*v ≤ k*u := by
  have hh := Nat.mul_le_mul hc hv
  have hsq : (2*c*v)^2 ≤ (k*u)^2 := by nlinarith only [hh]
  by_contra! hn
  have hinc : k*u+1 ≤ 2*c*v := by omega
  have hm := Nat.mul_le_mul hinc hinc
  nlinarith only [hsq, hm]

#print axioms h_growth
#print axioms h_growth_all
#print axioms dyadic_square_bridge
#print axioms log_square_bridge
#print axioms squared_budget
end W13DyadicGap
