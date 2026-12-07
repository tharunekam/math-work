module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.Ring

public section

namespace Erdos77BinomialInverse

/-- Pair opposite terms of a rising factorial. Each pair, after scaling
both entries by 2, is trapped between the two consecutive centered squares. -/
theorem centered_rising (r a x : ℕ) (center : x+1=2*a+r)
    (wide : (r-1)^2+1≤2*x) :
    (x-1)^r ≤ 2^r*a.ascFactorial r ∧ 2^r*a.ascFactorial r ≤ x^r := by
  induction r using Nat.twoStepInduction generalizing a x with
  | zero => simp only [Nat.pow_zero,Nat.ascFactorial_zero,Nat.one_mul,Nat.le_refl,and_self]
  | one =>
    simp only [Nat.pow_one,Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.add_zero,Nat.mul_one]
    omega
  | more r ih _ =>
    have xp : 0<x := by omega
    have width := Nat.pow_le_pow_left (show r-1≤r+1 by omega) 2
    have w : (r+1)^2+1≤2*x := by simpa only [show r+2-1=r+1 by omega] using wide
    have sub := ih (a+1) x (by omega) (Nat.le_trans (Nat.add_le_add_right width 1) w)
    have pair : 4*a*(a+r+1)+(r+1)^2=x^2 := by
      rw [show x=2*a+r+1 by omega]
      ring
    have xx : x=(x-1)+1 := by omega
    have prev : (x-1)^2+2*x=x^2+1 := calc
      _ = (x-1)^2+2*((x-1)+1) := congrArg (fun w : ℕ => (x-1)^2+2*w) xx
      _ = ((x-1)+1)^2+1 := by ring
      _ = _ := by rw [←xx]
    have lo : (x-1)^2≤4*a*(a+r+1) := by omega
    have hi : 4*a*(a+r+1)≤x^2 := by omega
    have peel : a.ascFactorial (r+2)=(a*(a+r+1))*(a+1).ascFactorial r := calc
      _ = (a+(r+1))*((a+r)*a.ascFactorial r) := by rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
      _ = _ := by rw [←Nat.succ_ascFactorial a r]; ac_rfl
    have scale : 2^(r+2)*a.ascFactorial (r+2)=(4*a*(a+r+1))*(2^r*(a+1).ascFactorial r) := by
      rw [peel,Nat.pow_add]
      ring
    rw [scale,Nat.pow_add (x-1) r 2,Nat.pow_add x r 2]
    constructor
    · simpa only [Nat.mul_comm ((x-1)^r) ((x-1)^2)] using Nat.mul_le_mul lo sub.1
    · simpa only [Nat.mul_comm (x^r) (x^2)] using Nat.mul_le_mul hi sub.2

/-- Centered bounds for the ordinary binomial coefficient, including all
integer roundings. -/
theorem centered_choose (n r : ℕ) (fits : r≤n+1) (wide : (r-1)^2+1≤2*(2*n+1-r)) :
    (2*n-r)^r ≤ 2^r*(r.factorial*n.choose r) ∧
    2^r*(r.factorial*n.choose r) ≤ (2*n+1-r)^r := by
  let a := n+1-r
  let x := 2*n+1-r
  have hx : x+1=2*a+r := by dsimp [a,x]; omega
  have c := centered_rising r a x hx wide
  have p : n.descFactorial r=a.ascFactorial r := by
    rw [←Nat.add_descFactorial_eq_ascFactorial' a r,show a+r-1=n by dsimp [a]; omega]
  rw [←Nat.descFactorial_eq_factorial_mul_choose,p]
  simpa only [show x-1=2*n-r by dsimp [x]; omega] using c

end Erdos77BinomialInverse

#print axioms Erdos77BinomialInverse.centered_rising
#print axioms Erdos77BinomialInverse.centered_choose
