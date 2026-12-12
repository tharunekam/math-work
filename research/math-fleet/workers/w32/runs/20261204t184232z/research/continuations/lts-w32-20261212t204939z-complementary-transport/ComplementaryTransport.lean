import Mathlib

namespace Fleet661ComplementaryTransport

/-- Reversing the translated edge produces the shift by twice the translation. -/
theorem reverse_translation_norm (ax ay bx b_y dx dy : ℚ) :
    (bx-dx-(ax+dx))^2+(b_y-dy-(ay+dy))^2 =
      (ax-bx+2*dx)^2+(ay-b_y+2*dy)^2 := by ring

/-- The dot product of a nonzero isotropic vector with a nonisotropic vector is nonzero. -/
theorem isotropic_dot_ne_zero {F : Type*} [Field F]
    (wx wy dx dy : F) (hw : wx^2+wy^2=0)
    (hxy : wx ≠ 0 ∨ wy ≠ 0) (hd : dx^2+dy^2 ≠ 0) :
    wx*dx+wy*dy ≠ 0 := by
  have hx : wx ≠ 0 := by
    intro hz
    have hy2 : wy^2=0 := by simpa [hz] using hw
    have hy : wy=0 := by
      by_contra h
      exact (pow_ne_zero 2 h) hy2
    exact hxy.elim (fun h => h hz) (fun h => h hy)
  intro hz
  have he : wx^2*(dx^2+dy^2) =
      (wx*dx+wy*dy)*(wx*dx-wy*dy)+(wx^2+wy^2)*dy^2 := by ring
  have hzprod : wx^2*(dx^2+dy^2)=0 := by
    calc
      _ = (wx*dx+wy*dy)*(wx*dx-wy*dy)+(wx^2+wy^2)*dy^2 := he
      _ = 0 := by rw [hz, hw]; ring
  exact (mul_ne_zero (pow_ne_zero 2 hx) hd) hzprod

/-- Exact scaled numerator after reversing a rational edge of integral squared norm. -/
theorem translated_integral_norm_numerator
    (q wx wy dx dy L : ℤ) (h : wx^2+wy^2=q^2*L) :
    (wx+2*q*dx)^2+(wy+2*q*dy)^2 =
      q*(q*(L+4*(dx^2+dy^2))+4*(wx*dx+wy*dy)) := by
  calc
    _ = wx^2+wy^2+4*q*(wx*dx+wy*dy)+4*q^2*(dx^2+dy^2) := by ring
    _ = _ := by rw [h]; ring

/-- Strict monotonicity of the shifted squared labels for the positive odd witness list. -/
theorem shifted_witness_strict (c h k : ℝ)
    (hc : -1 < c) (hhk : h < k) (hs : 4 ≤ h+k) :
    h^2+4*c*h+4 < k^2+4*c*k+4 := by
  have hp : 0 < k-h := sub_pos.mpr hhk
  have hq : 0 < k+h+4*c := by linarith
  have hm : 0 < (k-h)*(k+h+4*c) := mul_pos hp hq
  calc
    h^2+4*c*h+4 < h^2+4*c*h+4+(k-h)*(k+h+4*c) := by linarith
    _ = _ := by ring

end Fleet661ComplementaryTransport
