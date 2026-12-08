import Mathlib

namespace Fleet661

-- Research-only algebraic interfaces. No claim of kernel verification.
theorem orientation_square_pin_expansion (p ax ay bx byCoord : ℤ) :
    (p^2*ax-bx)^2 + (p^2*ay-byCoord)^2 =
      bx^2+byCoord^2 + p^2*(p^2*(ax^2+ay^2)-2*(ax*bx+ay*byCoord)) := by
  ring

theorem orientation_square_pin_dvd_iff (p ax ay bx byCoord : ℤ) :
    p^2 ∣ (p^2*ax-bx)^2 + (p^2*ay-byCoord)^2 ↔
      p^2 ∣ bx^2+byCoord^2 := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k-(p^2*(ax^2+ay^2)-2*(ax*bx+ay*byCoord)), ?_⟩
    linear_combination hk - (orientation_square_pin_expansion p ax ay bx byCoord)
  · rintro ⟨k,hk⟩
    refine ⟨k+(p^2*(ax^2+ay^2)-2*(ax*bx+ay*byCoord)), ?_⟩
    rw [orientation_square_pin_expansion, hk]
    ring

theorem orientation_exponent_one_counterexample :
    (5:ℤ) ∣ (-19)^2+(-18)^2 ∧
    ¬ (5:ℤ)^2 ∣ (-19)^2+(-18)^2 ∧
    (5:ℤ)^2 ∣ ((-15)-(-19))^2+((-15)-(-18))^2 := by
  norm_num

theorem orientation_equal_radius_pin_dot (ax ay bx byCoord cx cy : ℝ)
    (hNorm : bx^2+byCoord^2 = cx^2+cy^2)
    (hDist : (ax-bx)^2+(ay-byCoord)^2 = (ax-cx)^2+(ay-cy)^2) :
    ax*bx+ay*byCoord = ax*cx+ay*cy := by
  nlinarith only [hNorm, hDist]

theorem orientation_dot_det_identity (ax ay bx byCoord : ℝ) :
    (ax*bx+ay*byCoord)^2 + (ax*byCoord-ay*bx)^2 =
      (ax^2+ay^2)*(bx^2+byCoord^2) := by
  ring

theorem orientation_equal_dot_det_square (ax ay bx byCoord cx cy : ℝ)
    (hNorm : bx^2+byCoord^2 = cx^2+cy^2)
    (hDot : ax*bx+ay*byCoord = ax*cx+ay*cy) :
    (ax*byCoord-ay*bx)^2 = (ax*cy-ay*cx)^2 := by
  calc
    (ax*byCoord-ay*bx)^2 =
        (ax^2+ay^2)*(bx^2+byCoord^2)-(ax*bx+ay*byCoord)^2 := by
      linear_combination orientation_dot_det_identity ax ay bx byCoord
    _ = (ax^2+ay^2)*(cx^2+cy^2)-(ax*cx+ay*cy)^2 := by rw [hNorm,hDot]
    _ = (ax*cy-ay*cx)^2 := by
      linear_combination -(orientation_dot_det_identity ax ay cx cy)

theorem orientation_dot_det_injective (ax ay bx byCoord cx cy : ℝ)
    (ha : ax^2+ay^2 ≠ 0)
    (hDot : ax*bx+ay*byCoord = ax*cx+ay*cy)
    (hDet : ax*byCoord-ay*bx = ax*cy-ay*cx) :
    bx=cx ∧ byCoord=cy := by
  have hx : (ax^2+ay^2)*(bx-cx)=0 := by
    linear_combination ax*hDot-ay*hDet
  have hy : (ax^2+ay^2)*(byCoord-cy)=0 := by
    linear_combination ay*hDot+ax*hDet
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left ha),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left ha)⟩

end Fleet661
