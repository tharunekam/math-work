module
public import RamseyEightThirdsFactorial
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

public section

namespace Erdos77ProfileBarrier

/-- At the mixed-fiber order needed to exclude rank k−3 for an odd
k≥7, even twice the binomial load already reaches the full denominator. -/
theorem odd_profile_load (s : ℕ) :
    let k := 2*s+7
    let n := (3*k-5)*(2^(s+1)+1)+1
    2^(k.choose 2) ≤ 2*(k.choose 2)*(n-2).choose (k-2) := by
  let h := 2*s+5
  let u := s+1
  let K := (2*s+7)*(s+3)
  let n := (3*h+1)*(2^u+1)+1
  have hp : 0<h := by dsimp [h]; omega
  have size : 3*h*2^u≤(n-2)+1-h := by
    dsimp only [n]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega
  have low : (3*h)^h*2^(u*h) ≤ h.factorial*((n-2).choose h) := calc
    _ = (3*h*2^u)^h := by rw [Nat.mul_pow (3*h) (2^u) h,Nat.pow_mul 2 u h]
    _ ≤ ((n-2)+1-h)^h := Nat.pow_le_pow_left size _
    _ ≤ (n-2).descFactorial h := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _
  have less : 3*h≤K := by dsimp [K,h]; nlinarith
  have product : h.factorial*(8^h*2^(u*h)) ≤ h.factorial*(K*((n-2).choose h)) := calc
    _ = (8^h*h.factorial)*2^(u*h) := by ac_rfl
    _ ≤ (3*h*(3*h)^h)*2^(u*h) := Nat.mul_le_mul_right _ (factorial_eight h hp)
    _ = 3*h*((3*h)^h*2^(u*h)) := by ac_rfl
    _ ≤ 3*h*(h.factorial*((n-2).choose h)) := Nat.mul_le_mul_left _ low
    _ ≤ K*(h.factorial*((n-2).choose h)) := Nat.mul_le_mul_right _ less
    _ = _ := by ac_rfl
  have simple : 8^h*2^(u*h)≤K*((n-2).choose h) := by
    by_contra contra
    have smaller := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge contra) h.factorial_pos
    omega
  have ex : K=u*h+3*h+1 := by dsimp [K,u,h]; ring
  have eight : 2^(3*h)=8^h := by rw [Nat.pow_mul]
  have power : 2^K=2*(8^h*2^(u*h)) := by
    rw [ex,Nat.pow_succ,Nat.pow_add,eight]
    ac_rfl
  have pair : (2*s+7).choose 2=K := by
    rw [Nat.choose_two_right,show 2*s+7-1=(s+3)*2 by omega,←Nat.mul_assoc,
      Nat.mul_div_cancel _ (by decide)]
  dsimp only
  rw [pair,show 2*s+7-2=h by dsimp [h]; omega,
      show 3*(2*s+7)-5=3*h+1 by dsimp [h]; omega]
  change 2^K≤2*K*((n-2).choose h)
  rw [power,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ simple

/-- The lopsided sufficient condition with multiplier exp(1) fails strictly
at every such profile order, regardless of k. -/
theorem odd_profile_lopsided_failure (s : ℕ) :
    let k := 2*s+7
    let n := (3*k-5)*(2^(s+1)+1)+1
    (2:ℝ)^(k.choose 2) < Real.exp 1*(((k.choose 2)*(n-2).choose (k-2):ℕ):ℝ)+Real.exp 1 := by
  let k := 2*s+7
  let n := (3*k-5)*(2^(s+1)+1)+1
  let D := (k.choose 2)*(n-2).choose (k-2)
  have raw : 2^(k.choose 2)≤2*D := by simpa only [D,Nat.mul_assoc] using odd_profile_load s
  have bound : (2:ℝ)^(k.choose 2)≤2*(D:ℝ) := by exact_mod_cast raw
  have e : (2:ℝ)≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have bigger := mul_le_mul_of_nonneg_right e (show (0:ℝ)≤D by positivity)
  change (2:ℝ)^(k.choose 2)<Real.exp 1*(D:ℝ)+Real.exp 1
  linarith [Real.exp_pos (1:ℝ)]

end Erdos77ProfileBarrier

#print axioms Erdos77ProfileBarrier.odd_profile_load
#print axioms Erdos77ProfileBarrier.odd_profile_lopsided_failure
