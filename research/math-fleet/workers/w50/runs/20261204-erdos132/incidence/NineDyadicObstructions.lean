import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.NineDyadicObstructions

/-- Fixed four cross gaps on a line determine the product of the diagonal
gaps, including when one of those gaps is zero. -/
theorem angular_product (a b c d A B C D : ℝ)
    (ac : (a-c)^2=(A-C)^2) (ad : (a-d)^2=(A-D)^2)
    (bc : (b-c)^2=(B-C)^2) (bd : (b-d)^2=(B-D)^2) :
    (a-b)*(c-d)=(A-B)*(C-D) := by
  linear_combination (-ac+ad+bc-bd)/2

theorem no_simultaneous_growth {a b A B : ℝ} (ha : 0≤a) (hb : 0≤b)
    (up : a<A) (vp : b<B) (product : a*b=A*B) : False := by
  have posB : 0<B := hb.trans_lt vp
  have step := mul_lt_mul_of_pos_right up posB
  have weak := mul_le_mul_of_nonneg_left vp.le ha
  linarith only [step,weak,product]

/-- Three distinct values cannot have both their sum with their reciprocal
fixed after the same nonzero scaling. Written without division. -/
theorem two_roots {a b c s : ℝ} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (one : a^2+1=s*a) (two : b^2+1=s*b) (three : c^2+1=s*c) : False := by
  have h : (a-b)*(a+b-s)=0 := by linear_combination one-two
  have k : (a-c)*(a+c-s)=0 := by linear_combination one-three
  have p := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ab)
  have q := (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr ac)
  exact bc (by linarith only [p,q])

/-- The three rows of a nonzero skew sign matrix of order three cannot all
have their two off-diagonal entries of equal sign. -/
theorem three_rotating_hubs {ab bc ca : ℝ}
    (row_a : 0 < ab*(-ca)) (row_b : 0 < bc*(-ab)) (row_c : 0 < ca*(-bc)) : False := by
  have combined := mul_pos (mul_pos row_a row_b) row_c
  have square := sq_nonneg (ab*bc*ca)
  nlinarith only [combined,square]

end Erdos132.NineDyadicObstructions
#print axioms Erdos132.NineDyadicObstructions.angular_product
#print axioms Erdos132.NineDyadicObstructions.no_simultaneous_growth
#print axioms Erdos132.NineDyadicObstructions.two_roots
#print axioms Erdos132.NineDyadicObstructions.three_rotating_hubs
