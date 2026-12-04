import Mathlib

noncomputable section

namespace WastlundSchurPair

/-- Pointwise invariant for a real polynomial and its reversal on the closed disk. -/
def Good (u v : ℂ) := u ≠ 0 ∧ ‖v‖ ≤ ‖u‖

theorem initial {u : ℂ} (hu : u ≠ 0) : Good u u := ⟨hu,le_rfl⟩

theorem scale {u v : ℂ} {c : ℂ} (hc : c ≠ 0) (h : Good (c*u) (c*v)) : Good u v := by
  refine ⟨fun hu => h.1 (by rw [hu,mul_zero]),?_⟩
  have hv := h.2
  rw [norm_mul,norm_mul] at hv
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)).mp hv

theorem difference (a b : ℝ) (u v : ℂ) :
    Complex.normSq ((a:ℂ)*u+(b:ℂ)*v) - Complex.normSq ((b:ℂ)*u+(a:ℂ)*v) =
      (a^2-b^2)*(Complex.normSq u-Complex.normSq v) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero]
  ring

/-- One real Schur step. This proves closed-disk nonvanishing using only
a norm inequality; it needs neither root counts nor the maximum principle. -/
theorem lift {a b : ℝ} (hsep : |b| < |a|) {u v w : ℂ}
    (h : Good u v) (hw : ‖w‖ ≤ 1) :
    Good ((a:ℂ)*u+(b:ℂ)*(w*v)) ((b:ℂ)*u+(a:ℂ)*(w*v)) := by
  have hv : ‖w*v‖ ≤ ‖u‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg v)).trans (by simpa using h.2)
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr h.1
  have hb : ‖(b:ℂ)*(w*v)‖ < ‖(a:ℂ)*u‖ := by
    calc
      _ = |b| * ‖w*v‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ |b| * ‖u‖ := mul_le_mul_of_nonneg_left hv (abs_nonneg b)
      _ < |a| * ‖u‖ := mul_lt_mul_of_pos_right hsep ha
      _ = _ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hn : 0 ≤ Complex.normSq u - Complex.normSq (w*v) := by
    rw [← Complex.sq_norm,← Complex.sq_norm]
    exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv)
  have hs : 0 ≤ a^2-b^2 := by
    have h' := (sq_lt_sq₀ (abs_nonneg b) (abs_nonneg a)).mpr hsep
    rw [sq_abs,sq_abs] at h'
    linarith
  refine ⟨?_,?_⟩
  · intro hz
    have he : (a:ℂ)*u = -((b:ℂ)*(w*v)) := by linear_combination hz
    rw [he,norm_neg] at hb
    exact lt_irrefl _ hb
  · have he := difference a b u (w*v)
    have h' : Complex.normSq ((b:ℂ)*u+(a:ℂ)*(w*v)) ≤
        Complex.normSq ((a:ℂ)*u+(b:ℂ)*(w*v)) := by linarith [mul_nonneg hs hn]
    rw [← Complex.sq_norm,← Complex.sq_norm] at h'
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

end WastlundSchurPair
