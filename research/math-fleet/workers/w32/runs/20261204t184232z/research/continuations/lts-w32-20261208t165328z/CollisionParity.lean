import Mathlib

namespace Fleet661

/-- Equal squared distances force even squared norm of the opposing difference. -/
theorem collision_even_difference_norm (x y u v r s : ℤ)
    (h : (x-u)^2+(y-v)^2 = (x-r)^2+(y-s)^2) :
    2 ∣ (u-r)^2+(v-s)^2 := by
  refine ⟨(x-r)*(u-r)+(y-s)*(v-s), ?_⟩
  nlinarith

/-- The positive even residual factor yields the improved constant. -/
theorem collision_common_ideal_parity_bound (Q J F T U : ℝ)
    (hQ : 0 ≤ Q) (hJ : 2 ≤ J) (hF : 0 ≤ F)
    (hFU : F ≤ U) (hT : 0 ≤ T)
    (hsize : Q*J ≤ 4*T*F^2) : Q ≤ 2*T*U^2 := by
  have h1 := mul_le_mul_of_nonneg_left hJ hQ
  have hU : 0 ≤ U := le_trans hF hFU
  have h2 : F*F ≤ U*U := mul_le_mul hFU hFU hF hU
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*T by positivity)
  nlinarith

end Fleet661
