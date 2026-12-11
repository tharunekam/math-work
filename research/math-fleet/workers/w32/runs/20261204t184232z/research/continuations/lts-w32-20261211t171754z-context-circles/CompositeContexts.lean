import Mathlib
namespace Fleet661

theorem context_mixed_target_forces_norm_eq (p q p' q' c l : ℝ)
    (hl : l ≠ 0) (hdisc : p' = l^2*q)
    (hconstant : p' = l*(p-c)) (hleading : q'-c = l*q) :
    q'=p := by
  have h : l*(l*q-(p-c)) = 0 := by
    linear_combination hconstant - hdisc
  rcases mul_eq_zero.mp h with h0 | h0
  · exact (hl h0).elim
  · linarith

theorem context_mixed_varying_target_ratio (p q p' q' c c' l : ℝ)
    (hl : l ≠ 0) (hdisc : p'*c' = l^2*c*q)
    (hconstant : p' = l*(p-c)) (hleading : q'-c' = l*q) :
    q'*c=p*c' := by
  have h : l*((p-c)*c'-l*c*q)=0 := by
    linear_combination hdisc - c'*hconstant
  rcases mul_eq_zero.mp h with h0 | h0
  · exact (hl h0).elim
  · linear_combination -h0 + c*hleading

end Fleet661
