prelude
import GeneralFrontiers

namespace Rule30UniformSlope

open Rule30GeneralFrontiers (Dynamics Records threshold universal)

private theorem linear_power (k : Nat) (h : 0<k) : 2*k≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero:k=0
    · subst k; decide
    · have a:=ih (by omega)
      rw [Nat.pow_succ]
      omega

private theorem bounds (n : Nat) : 2+n≤threshold n ∧ n*n≤threshold n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pow:=linear_power (threshold n-1) (by omega)
    rw [threshold,Nat.succ_mul,Nat.mul_succ]
    omega

/-- For every accuracy parameter q, all normalized rows with defined first records
have eventual slope at least 2−1/q with the same explicit index bound. -/
theorem uniform_lower (R : Nat → Nat → Bool) (rule : Dynamics R) (a : Nat → Nat)
    (h : Records R a) (q s : Nat) (pos : 0<q) (large : 2*q*q+1≤s) :
    q*(2*s-a s)≤s := by
  let n:=s/q
  have dom : 2*q≤n:=(Nat.le_div_iff_mul_le pos).2 (by omega)
  have mult : q*n≤s:=Nat.mul_div_le s q
  have rem:=Nat.mod_lt s pos
  have divide:=Nat.mod_add_div s q
  change s%q+q*n=s at divide
  have npos : 1≤n:=by omega
  have cap1 : 2*q*n≤n*n:=Nat.mul_le_mul_right n dom
  have cap2 : q≤q*n:=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q npos
  have cap3 : q*(n+1)≤n*n:=by
    rw [Nat.mul_assoc,Nat.two_mul] at cap1
    rw [Nat.mul_succ]
    omega
  have bound:=(bounds n).2
  have before : s<threshold n:=by rw [Nat.mul_succ] at cap3; omega
  have main:=universal R rule a h n s (by omega) before
  exact Nat.le_trans (Nat.mul_le_mul_left q (show 2*s-a s≤n by omega)) mult

end Rule30UniformSlope
#print axioms Rule30UniformSlope.uniform_lower
