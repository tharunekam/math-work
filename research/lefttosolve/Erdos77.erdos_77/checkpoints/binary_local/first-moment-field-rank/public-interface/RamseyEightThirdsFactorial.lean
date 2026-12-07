module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

public section

namespace Erdos77ProfileBarrier

/-- Six times the initial four binomial terms, with three powers of
the denominator cleared. -/
private def trunc (n j : ℤ) : ℤ :=
  6*n^3+6*j*n^2+3*j*(j-1)*n+j*(j-1)*((j:ℤ)-2)

private theorem trunc_lower (n j : ℕ) :
    (n:ℤ)^j*trunc n j ≤ 6*(n:ℤ)^3*((n:ℤ)+1)^j := by
  induction j with
  | zero => simp [trunc]
  | succ j ih =>
    have nonneg : (0:ℤ)≤j*((j:ℤ)-1)*((j:ℤ)-2) := by
      by_cases zero : j=0
      · simp [zero]
      by_cases one : j=1
      · simp [one]
      have a : (0:ℤ)≤j := by positivity
      have b : (0:ℤ)≤(j:ℤ)-1 := by omega
      have c : (0:ℤ)≤(j:ℤ)-2 := by omega
      exact mul_nonneg (mul_nonneg a b) c
    have id : ((n:ℤ)+1)*trunc n j-(n:ℤ)*trunc n ((j:ℤ)+1)=j*((j:ℤ)-1)*((j:ℤ)-2) := by
      unfold trunc
      ring
    have step : (n:ℤ)*trunc n ((j:ℤ)+1)≤((n:ℤ)+1)*trunc n j := by omega
    push_cast
    calc
      (n:ℤ)^(j+1)*trunc n ((j:ℤ)+1) = (n:ℤ)^j*((n:ℤ)*trunc n ((j:ℤ)+1)) := by
        rw [pow_succ,mul_assoc]
      _ ≤ (n:ℤ)^j*(((n:ℤ)+1)*trunc n j) := mul_le_mul_of_nonneg_left step (by positivity)
      _ = ((n:ℤ)+1)*((n:ℤ)^j*trunc n j) := by ring
      _ ≤ ((n:ℤ)+1)*(6*(n:ℤ)^3*((n:ℤ)+1)^j) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem eight_thirds_step (n : ℕ) (pos : 0<n) : 8*n^(n+1)≤3*(n+1)^(n+1) := by
  have bound := trunc_lower n (n+1)
  push_cast at bound
  have v : (16:ℤ)*n^3≤trunc n ((n:ℤ)+1) := by
    unfold trunc
    have pos' : (1:ℤ)≤n := by omega
    nlinarith [mul_nonneg (show (0:ℤ)≤n by positivity) (show (0:ℤ)≤n-1 by omega)]
  have low := (mul_le_mul_of_nonneg_left v (show (0:ℤ)≤(n:ℤ)^(n+1) by positivity)).trans bound
  have zero : (0:ℤ)<2*(n:ℤ)^3 := by positivity
  have final : (8:ℤ)*(n:ℤ)^(n+1)≤3*((n:ℤ)+1)^(n+1) := by
    by_contra high
    have h : (0:ℤ)<8*(n:ℤ)^(n+1)-3*((n:ℤ)+1)^(n+1) := by omega
    nlinarith only [low,mul_pos zero h]
  exact_mod_cast final

/-- An explicit factorial upper bound from only four binomial terms. -/
theorem factorial_eight (r : ℕ) (pos : 0<r) : 8^r*r.factorial ≤ 3*r*(3*r)^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases z : r=0
    · subst r
      decide
    have rp : 0<r := by omega
    calc
      8^(r+1)*(r+1).factorial = 8*(r+1)*(8^r*r.factorial) := by
        rw [pow_succ,Nat.factorial_succ]
        ring
      _ ≤ 8*(r+1)*(3*r*(3*r)^r) := Nat.mul_le_mul_left _ (ih rp)
      _ = (3^(r+1)*(r+1))*(8*r^(r+1)) := by rw [mul_pow]; simp only [pow_succ]; ring
      _ ≤ (3^(r+1)*(r+1))*(3*(r+1)^(r+1)) := Nat.mul_le_mul_left _ (eight_thirds_step r rp)
      _ = 3*(r+1)*(3*(r+1))^(r+1) := by rw [mul_pow]; ring

end Erdos77ProfileBarrier

#print axioms Erdos77ProfileBarrier.eight_thirds_step
#print axioms Erdos77ProfileBarrier.factorial_eight
