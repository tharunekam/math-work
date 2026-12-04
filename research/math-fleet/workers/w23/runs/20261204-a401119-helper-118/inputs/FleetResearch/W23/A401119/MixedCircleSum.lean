import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.MixedCircleCore
import Mathlib

namespace MathFleet.W23.A401119

section
variable {K : Type*} [Field K]

def mixedCircleSum (z : K) : ℕ → K
  | 0 => 0
  | j+1 => mixedCircleSum z j + (z^(j+1)+(z⁻¹)^(j+1))

theorem mixedCircleSum_mul (z : K) (hz : z ≠ 0) (j : ℕ) :
    mixedCircleSum z j * (z-1) = z^(j+1)-z+1-(z⁻¹)^j := by
  induction j with
  | zero => simp [mixedCircleSum]
  | succ j ih =>
    rw [mixedCircleSum,add_mul,ih,pow_succ z (j+1),pow_succ (z⁻¹) j]
    linear_combination (z⁻¹)^j * (inv_mul_cancel₀ hz : z⁻¹*z=1)

theorem mixedCircleSum_eq_one [CharP K 2] (z : K) (j : ℕ)
    (hz : z ≠ 0) (hne : z ≠ 1) (hpow : z^(2*j+1)=1) :
    mixedCircleSum z j = 1 := by
  have hi : z^(j+1)=(z⁻¹)^j := by
    apply mul_right_cancel₀ (pow_ne_zero j hz)
    rw [← pow_add,← inv_pow,inv_mul_cancel₀ (pow_ne_zero j hz),
      show j+1+j=2*j+1 by omega,hpow]
  have hh := mixedCircleSum_mul z hz j
  rw [hi] at hh
  have hchar : (2:K)=0 := CharP.cast_eq_zero K 2
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hh - (z-1)*hchar

end

section
variable {K : Type*} [Field K] [CharP K 2]

theorem mixedCircleSum_trace_zero (m : ℕ) (z r : K) (j : ℕ)
    (hall : ∀ i, i < j → asTraceSum m (r*(z^(i+1)+(z⁻¹)^(i+1)))=0) :
    asTraceSum m (r*mixedCircleSum z j)=0 := by
  induction j with
  | zero => simp [mixedCircleSum,asTraceSum]
  | succ j ih =>
    rw [mixedCircleSum,mul_add,asTraceSum_add,ih (fun i hi => hall i (by omega)),
      hall j (by omega),zero_add]

theorem exists_mixed_circle_trace_selector {m j : ℕ} {z r : K}
    (hz : z ≠ 0) (hne : z ≠ 1) (hpow : z^(2*j+1)=1)
    (hconj : z^(2^m)=z⁻¹) (hfix : r^(2^m)=r) (htr : asTraceSum m r=1) :
    ∃ i, i < j ∧ asTraceSum m (r*(z^(i+1)+(z⁻¹)^(i+1)))=1 := by
  by_contra H
  push_neg at H
  let F := iterateFrobenius K 2 m
  change F r = r at hfix
  change F z = z⁻¹ at hconj
  have hzero (i : ℕ) (hi : i < j) :
      asTraceSum m (r*(z^(i+1)+(z⁻¹)^(i+1)))=0 := by
    apply (direction_trace_bit_of_fixed (m:=m) (z:=r*(z^(i+1)+(z⁻¹)^(i+1))) ?_).resolve_right (H i hi)
    change F (r*(z^(i+1)+(z⁻¹)^(i+1)))=_
    rw [map_mul,map_add,map_pow,map_pow,map_inv₀,hfix,hconj,inv_inv,add_comm]
  have h := mixedCircleSum_trace_zero m z r j hzero
  rw [mixedCircleSum_eq_one z j hz hne hpow,mul_one,htr] at h
  exact one_ne_zero h

end

end MathFleet.W23.A401119
