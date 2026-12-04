import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SignedPowerChart
import FleetResearch.W23.A401119.SignedPositiveChart
import FleetResearch.W23.A401119.SignedNegativeChart
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem circle_shift_norm_value {K:Type*} [Field K] [CharP K 2] {z:K} {h s:ℕ}
    (hz:z≠0) (hz1:z^h=1) (hh:h∣2^s+1) : (1+z)^(2^s+1)=z+z⁻¹ := by
  obtain ⟨r,hr⟩:=hh
  have H : z^(2^s)*z=1:=by rw [←pow_succ,hr,pow_mul,hz1,one_pow]
  have hi : z^(2^s)=z⁻¹:=by
    apply mul_right_cancel₀ hz
    rw [H,inv_mul_cancel₀ hz]
  rw [pow_succ,add_pow_char_pow,one_pow,hi]
  calc
    (1+z⁻¹)*(1+z)=(z+z⁻¹)+(1+z⁻¹*z) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hz,CharTwo.add_self_eq_zero,add_zero]

theorem circle_shift_separates {K:Type*} [Field K] [CharP K 2] {z w:K} {h s:ℕ}
    (hz:z≠0) (hw:w≠0) (hz1:z^h=1) (hw1:w^h=1) (hh:h∣2^s+1)
    (he:(1+z)^h=(1+w)^h) : z=w ∨ z=w⁻¹ := by
  obtain ⟨r,hr⟩:=hh
  have Hu : (1+z)^(2^s+1)=(1+w)^(2^s+1):=by rw [hr,pow_mul,pow_mul,he]
  rw [circle_shift_norm_value hz hz1 ⟨r,hr⟩,circle_shift_norm_value hw hw1 ⟨r,hr⟩] at Hu
  have Hp : (z-w)*(z*w-1)=0:=by
    have H:=congrArg (fun a:K=>a*(z*w)) Hu
    change (z+z⁻¹)*(z*w)=(w+w⁻¹)*(z*w) at H
    rw [add_mul,add_mul,show z⁻¹*(z*w)=(z⁻¹*z)*w by ring,show w⁻¹*(z*w)=(w⁻¹*w)*z by ring,
      inv_mul_cancel₀ hz,inv_mul_cancel₀ hw,one_mul,one_mul] at H
    linear_combination H
  rcases mul_eq_zero.mp Hp with H|H
  · exact Or.inl (sub_eq_zero.mp H)
  · right
    apply mul_right_cancel₀ hw
    rw [sub_eq_zero.mp H,inv_mul_cancel₀ hw]

end

end MathFleet.W23.A401119
