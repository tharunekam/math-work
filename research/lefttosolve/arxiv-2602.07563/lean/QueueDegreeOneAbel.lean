import Mathlib

noncomputable section
namespace WastlundQueueDegreeOne

theorem inverse_gap {P : ℂ} (hP : 12/25 ≤ ‖P‖) : ‖P⁻¹‖ ≤ 21/10 := by
  rw [norm_inv,←one_div]
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem divided_variation {P Q : ℂ} {f g L : ℝ} (hg : 0 ≤ g) (hf : g ≤ f) (hg2 : g ≤ 2)
    (hP : 12/25 ≤ ‖P‖) (hQ : 12/25 ≤ ‖Q‖) (hd : ‖Q-P‖ ≤ L) :
    ‖(f:ℂ)/P-(g:ℂ)/Q‖ ≤ 3*(f-g)+9*L := by
  have hp : P ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : Q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : (f:ℂ)/P-(g:ℂ)/Q =
      ((f-g:ℝ):ℂ)*P⁻¹+(g:ℂ)*P⁻¹*(Q-P)*Q⁻¹ := by
    push_cast
    field_simp [hp,hq] <;> ring
  rw [hid]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg,
    abs_of_nonneg (sub_nonneg.mpr hf)]
  have hiP := inverse_gap hP
  have hiQ := inverse_gap hQ
  have e₁ := mul_le_mul_of_nonneg_left hiP (sub_nonneg.mpr hf)
  have hL : 0 ≤ L := (norm_nonneg (Q-P)).trans hd
  have e₂ : g*‖P⁻¹‖*‖Q-P‖*‖Q⁻¹‖ ≤ 2*(21/10)*L*(21/10) := by
    gcongr
  linarith only [e₁,e₂,sub_nonneg.mpr hf,(norm_nonneg (Q-P)).trans hd]

theorem denominator_variation {A B C D : ℝ} {u : ℂ} (hA : C ≤ A) (hB : D ≤ B) (hu : ‖u‖ ≤ 1) :
    ‖(1+(C:ℂ)-(D:ℂ)*u)-(1+(A:ℂ)-(B:ℂ)*u)‖ ≤ A-C+(B-D) := by
  have he : (1+(C:ℂ)-(D:ℂ)*u)-(1+(A:ℂ)-(B:ℂ)*u) =
      ((B-D:ℝ):ℂ)*u-((A-C:ℝ):ℂ) := by push_cast; ring
  rw [he]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hA),
    abs_of_nonneg (sub_nonneg.mpr hB)]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hB)]

theorem recenter_step {s q P G Z D : ℂ} (hZ : Z ≠ 0)
    (hs : s=G/Z*q+D/Z) (hP : (Z-G)*P=D) : s-P=G/Z*(q-P) := by
  rw [hs]
  field_simp [hZ]
  linear_combination -hP

end WastlundQueueDegreeOne
