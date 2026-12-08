import Mathlib

namespace OMA.ProgressionPartitions

/-- The registered stage reserve pays both the head singleton of every
frozen cell and the short tails of all complementary cells. Here X=M^θ,
T bounds the frozen lengths, and B counts the pre-freezing pieces. -/
theorem registered_endpoint_budget {θ X M B T:ℝ}
    (pos:0<θ) (small:θ≤1/32) (Xpos:0<X) (M0:0≤M) (B0:0≤B)
    (reserve:θ⁻¹≤θ*X) (tall:X^2≤T) (few:B*X^3≤8192*M) :
    M/T+B*(2+θ*X)≤θ*M := by
  have inv : (32:ℝ)≤θ⁻¹ := by
    rw [←one_div]
    exact (le_div_iff₀ pos).mpr (by linarith only [small])
  have mass : 32≤θ*X := inv.trans reserve
  have useX : 1024≤X := by
    have scaled := mul_le_mul_of_nonneg_right small Xpos.le
    linarith only [mass,scaled]
  have Ts : X≤T := by
    have h : X≤X^2 := by nlinarith only [useX,sq_nonneg (X-1)]
    exact h.trans tall
  have Tp : 0<T := Xpos.trans_le Ts
  have tθ : 2≤θ*T := by
    have h:θ*X≤θ*T := mul_le_mul_of_nonneg_left Ts pos.le
    linarith only [mass,h]
  have head : M/T≤θ*M/2 := by
    apply (div_le_iff₀ Tp).mpr
    have h:=mul_le_mul_of_nonneg_left tθ M0
    linarith only [h]
  have sq : (49152:ℝ)≤X^2 := by
    have h:=mul_le_mul useX useX (by norm_num : (0:ℝ)≤1024) Xpos.le
    nlinarith only [h]
  have six : 6*B*X≤M := by
    have h:=mul_le_mul_of_nonneg_left sq (mul_nonneg B0 Xpos.le)
    linarith only [h,few]
  have size : 2+θ*X≤3*(θ*X) := by linarith only [mass]
  have other : B*(2+θ*X)≤θ*M/2 := by
    have first:=mul_le_mul_of_nonneg_left size B0
    have last:=mul_le_mul_of_nonneg_left six pos.le
    linarith only [first,last]
  linarith only [head,other]

end OMA.ProgressionPartitions
