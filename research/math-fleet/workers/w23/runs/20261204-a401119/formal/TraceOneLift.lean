import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

/-- The input represented by a nonidentity element of the norm-one circle.
Replacing the parameter by its inverse selects the partner at increment one. -/
def normOneLift (w : K) : K := (w^2+1)⁻¹

theorem lift_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

theorem normOneLift_denom_ne_zero {w : K} (hw : w≠1) : w^2+1≠0 := by
  have h : w+1≠0 := fun e => hw (CharTwo.add_eq_zero.mp e)
  have hs := pow_ne_zero 2 h
  rwa [lift_square_add,one_pow] at hs

theorem normOneLift_ne_zero {w : K} (hw : w≠1) : normOneLift w≠0 :=
  inv_ne_zero (normOneLift_denom_ne_zero hw)

theorem normOneLift_add_one {w : K} (hw : w≠1) :
    normOneLift w+1=w^2/(w^2+1) := by
  have hd:=normOneLift_denom_ne_zero hw
  calc
    normOneLift w+1=(1+(w^2+1))/(w^2+1) := by
      rw [add_div, div_self hd,one_div,normOneLift]
    _ = _ := by rw [add_comm (w^2) 1,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem normOneLift_ratio {w : K} (hw : w≠1) :
    w^2=(normOneLift w+1)/normOneLift w := by
  apply (eq_div_iff (normOneLift_ne_zero hw)).mpr
  rw [normOneLift_add_one hw,normOneLift,div_eq_mul_inv]

theorem normOneLift_inv {w : K} (hw0 : w≠0) (hw1 : w≠1) :
    normOneLift w⁻¹=normOneLift w+1 := by
  have hs := pow_ne_zero 2 hw0
  rw [normOneLift_add_one hw1,normOneLift,inv_pow]
  have h : (w^2)⁻¹+1=(w^2+1)/(w^2) := by
    rw [add_div,div_self hs,one_div,add_comm]
  rw [h,inv_div]

theorem normOneLift_frobenius (w : K) (m : ℕ) :
    (normOneLift w)^(2^m)=normOneLift (w^(2^m)) := by
  have h : (w^2)^(2^m)=(w^(2^m))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold normOneLift
  rw [inv_pow,add_pow_char_pow,one_pow,h]

omit [CharP K 2] in
theorem normOneCircle_ne_zero {w : K} {m : ℕ} (h : w^(2^m+1)=1) : w≠0 := by
  intro e
  rw [e,zero_pow (Nat.succ_ne_zero (2^m))] at h
  exact zero_ne_one h

omit [CharP K 2] in
theorem normOneCircle_frobenius {w : K} {m : ℕ} (h : w^(2^m+1)=1) :
    w^(2^m)=w⁻¹ := by
  have hn := normOneCircle_ne_zero h
  apply mul_right_cancel₀ hn
  rw [←pow_succ,h,inv_mul_cancel₀ hn]

/-- A circle element supplies both exact hypotheses used by the Dickson
derivative formula. No finite field, degree choice, or square root is assumed. -/
theorem normOneLift_trace_and_ratio {w : K} {m : ℕ}
    (h : w^(2^m+1)=1) (hw : w≠1) :
    (normOneLift w)^(2^m)=normOneLift w+1 ∧
    w^2=(normOneLift w+1)/normOneLift w := by
  refine ⟨?_,normOneLift_ratio hw⟩
  rw [normOneLift_frobenius,normOneCircle_frobenius h,normOneLift_inv (normOneCircle_ne_zero h) hw]

theorem normOneLift_injective : Function.Injective (normOneLift (K:=K)) := by
  intro w v h
  have hp := congrArg (fun a : K => a⁻¹) h
  have hs : w^2+1=v^2+1 := by simpa only [normOneLift,inv_inv] using hp
  have he : w^2=v^2 := add_right_cancel hs
  by_contra hne
  have ha : w+v≠0 := fun e => hne (CharTwo.add_eq_zero.mp e)
  have hz : (w+v)^2=0 := by rw [lift_square_add,he,CharTwo.add_self_eq_zero]
  exact (pow_ne_zero 2 ha) hz

/-- This is the exact criterion for the unordered input pairs to coincide.
It requires no finset encoding and can directly be used to separate witnesses. -/
theorem normOneLift_pair_iff {w v : K} (hw0 : w≠0) (hw1 : w≠1) :
    (normOneLift v=normOneLift w ∨ normOneLift v=normOneLift w+1) ↔
      (v=w ∨ v=w⁻¹) := by
  rw [← normOneLift_inv hw0 hw1]
  exact or_congr normOneLift_injective.eq_iff normOneLift_injective.eq_iff

theorem normOneLift_not_fixed {w : K} {m : ℕ} (h : w^(2^m+1)=1) (hw : w≠1) :
    (normOneLift w)^(2^m)≠normOneLift w := by
  intro fix
  have he := (normOneLift_trace_and_ratio h hw).1
  rw [fix] at he
  have hz : (0:K)=1 := add_left_cancel (show normOneLift w+0=normOneLift w+1 by rw [add_zero]; exact he)
  exact zero_ne_one hz

/-- The circle has odd order dividing 2^m+1: this explicit square root uses
only group arithmetic, independently of a finite-field square-root API. -/
omit [CharP K 2] in
theorem normOneCircle_has_square_root {z : K} {m : ℕ} (hm : 0 < m)
    (hz : z^(2^m+1)=1) : ∃ w : K, w^(2^m+1)=1 ∧ w^2=z := by
  cases m with
  | zero => omega
  | succ k =>
    refine ⟨z^(2^k+1),?_,?_⟩
    · rw [←pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
    · have he : (2^k+1)*2=(2^(k+1)+1)+1 := by rw [pow_succ]; omega
      rw [←pow_mul,he,pow_succ,hz,one_mul]

/-- Conversely, every trace-one input has a circle parameter in the very
same field. The square root is constructed by raising its ratio to 2^(m-1)+1. -/
theorem exists_normOneLift_of_trace_one {x : K} {m : ℕ} (hm : 0 < m)
    (htr : x^(2^m)=x+1) : ∃ w : K, w^(2^m+1)=1 ∧ w≠1 ∧ normOneLift w=x := by
  have hx : x≠0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero m (by decide : (2:ℕ)≠0)),zero_add] at htr
    exact zero_ne_one htr
  have hy : x+1≠0 := by
    intro h
    have hx1 : x=1 := CharTwo.add_eq_zero.mp h
    rw [h,hx1,one_pow] at htr
    exact one_ne_zero htr
  have hc : (x+1)^(2^m)=x := by rw [add_pow_char_pow,one_pow,htr,CharTwo.add_cancel_right]
  let z := (x+1)/x
  have hz0 : z≠0 := div_ne_zero hy hx
  have hz1 : z≠1 := by
    intro h
    have bad : x+1=x := by simpa using (div_eq_iff hx).mp h
    exact one_ne_zero (add_left_cancel (show x+1=x+0 by rw [add_zero]; exact bad))
  have hzq : z^(2^m)=z⁻¹ := by dsimp [z]; rw [div_pow,hc,htr,inv_div]
  have hz : z^(2^m+1)=1 := by rw [pow_succ,hzq,inv_mul_cancel₀ hz0]
  obtain ⟨w,hw,hwz⟩ := normOneCircle_has_square_root hm hz
  have hw1 : w≠1 := by
    intro e
    exact hz1 (by simpa [e] using hwz.symm)
  have hp : w^2*x=x+1 := (eq_div_iff hx).mp hwz
  have hr : (w^2+1)*x=1 := by
    rw [add_mul,hp,one_mul,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  refine ⟨w,hw,hw1,?_⟩
  apply mul_left_cancel₀ (normOneLift_denom_ne_zero hw1)
  rw [normOneLift,mul_inv_cancel₀ (normOneLift_denom_ne_zero hw1),hr]

end MathFleet.W23.A401119
