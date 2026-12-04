import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldReciprocalFactors
import FleetResearch.W23.A401119.GoldThreeEdges
import FleetResearch.W23.A401119.GoldEvaluation
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem reciprocal_sum_two_factors {K : Type*} [Field K] [CharP K 2] {x y : K}
    (ha : x*y≠0) (hb : (x+1)*(y+1)≠0) :
    (x*y)⁻¹+((x+1)*(y+1))⁻¹=1 ↔ (x+1)*y=1 ∨ (y+1)*x=1 := by
  let a:=x*y
  let b:=(x+1)*(y+1)
  have cl : (a*b)*(a⁻¹+b⁻¹)=a+b := by
    rw [mul_add,show a*b*a⁻¹=b*(a*a⁻¹) by ring,show a*b*b⁻¹=a*(b*b⁻¹) by ring,
      mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,mul_one,mul_one,add_comm]
  have hclear : a⁻¹+b⁻¹=1 ↔ a+b=a*b := by
    constructor
    · intro h
      rwa [h,mul_one,eq_comm] at cl
    · intro h
      apply mul_left_cancel₀ (mul_ne_zero ha hb)
      rw [cl,mul_one,h]
  have hprod : ((x+1)*y+1)*((y+1)*x+1)=(a+b)+(a*b) := by dsimp [a,b];ring
  change a⁻¹+b⁻¹=1 ↔ _
  rw [hclear,←CharTwo.add_eq_zero,←hprod,mul_eq_zero,CharTwo.add_eq_zero,CharTwo.add_eq_zero]

theorem negative_gold_fiber_one_descends {n d k : ℕ} (hn : n≠0) (hM : 2^n-1∣d+(2^k+1))
    (x : GaloisField 2 n) (hx : x≠0) (hx1 : x+1≠0)
    (hd : (x+1)^d+x^d=1) : x^(2^(3*k))=x := by
  let K:=GaloisField 2 n
  let S:=iterateFrobenius K 2 k
  have hy : S x≠0:=(map_ne_zero S).mpr hx
  have hy1 : S x+1≠0:=by simpa only [map_add,map_one] using (map_ne_zero S).mpr hx1
  have hc : (x*S x)⁻¹+((x+1)*(S x+1))⁻¹=1 := by
    rw [negative_gold_evaluation hn hM _ hx1,negative_gold_evaluation hn hM _ hx,add_pow_char_pow,
      one_pow,add_comm] at hd
    exact hd
  have h:=negative_gold_cubic_descent S x
    ((reciprocal_sum_two_factors (mul_ne_zero hx hy) (mul_ne_zero hx1 hy1)).mp hc)
  change ((x^(2^k))^(2^k))^(2^k)=x at h
  rwa [←pow_mul,←pow_mul,←pow_add,←pow_add,show k+k+k=3*k by omega] at h

end

end MathFleet.W23.A401119
