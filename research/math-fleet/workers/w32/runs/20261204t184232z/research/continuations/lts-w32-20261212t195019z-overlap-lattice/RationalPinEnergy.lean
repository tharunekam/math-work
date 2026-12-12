import Mathlib

namespace Fleet661RationalPinEnergy

/-- Cancel the full step multiplier in an actual rational-pin equality. -/
theorem primitive_direction_identity (q tx ty ax ay vx vy k : ℤ)
    (hq : q ≠ 0) (hk : k ≠ 0)
    (h : (q*ax-tx)^2+(q*ay-ty)^2 =
      (q*(ax+k*vx)-tx)^2+(q*(ay+k*vy)-ty)^2) :
    2*(tx*vx+ty*vy)=q*(2*(ax*vx+ay*vy)+k*(vx^2+vy^2)) := by
  have hz : (q*k)*(2*(tx*vx+ty*vy)-
      q*(2*(ax*vx+ay*vy)+k*(vx^2+vy^2))) = 0 := by
    calc
      _ = ((q*ax-tx)^2+(q*ay-ty)^2) -
          ((q*(ax+k*vx)-tx)^2+(q*(ay+k*vy)-ty)^2) := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hq hk))

/-- Two actual dot-product constraints and Bezout give determinant divisibility. -/
theorem congruence_determinant (q tx ty vx vy wx wy a b c r s : ℤ)
    (hbez : a*tx+b*ty+c*q=1)
    (hv : tx*vx+ty*vy=q*r)
    (hw : tx*wx+ty*wy=q*s) : q ∣ vx*wy-vy*wx := by
  refine ⟨a*(wy*r-vy*s)+b*(vx*s-wx*r)+c*(vx*wy-vy*wx), ?_⟩
  calc
    vx*wy-vy*wx = (a*tx+b*ty+c*q)*(vx*wy-vy*wx) := by rw [hbez, one_mul]
    _ = a*(wy*(tx*vx+ty*vy)-vy*(tx*wx+ty*wy))+
        b*(vx*(tx*wx+ty*wy)-wx*(tx*vx+ty*vy))+c*q*(vx*wy-vy*wx) := by ring
    _ = _ := by rw [hv, hw]; ring

/-- In the isotropic case the congruence lattice has norm divisibility. -/
theorem isotropic_direction_norm (q tx ty vx vy a b r s : ℤ)
    (hbez : a*tx^2+b*q=1)
    (ht : tx^2+ty^2=q*r)
    (hv : tx*vx+ty*vy=q*s) : q ∣ vx^2+vy^2 := by
  refine ⟨a*(s*(tx*vx-ty*vy)+r*vy^2)+b*(vx^2+vy^2), ?_⟩
  calc
    vx^2+vy^2 = (a*tx^2+b*q)*(vx^2+vy^2) := by rw [hbez, one_mul]
    _ = a*((tx*vx+ty*vy)*(tx*vx-ty*vy)+(tx^2+ty^2)*vy^2)+
        b*q*(vx^2+vy^2) := by ring
    _ = _ := by rw [ht, hv]; ring

/-- The equality equation permits at most one signed step in a direction. -/
theorem unique_direction_step (ax ay bx b_y vx vy k l : ℝ)
    (hn : vx^2+vy^2 ≠ 0)
    (hk : 2*(bx*vx+b_y*vy)=2*(ax*vx+ay*vy)+k*(vx^2+vy^2))
    (hl : 2*(bx*vx+b_y*vy)=2*(ax*vx+ay*vy)+l*(vx^2+vy^2)) : k=l := by
  have hz : (k-l)*(vx^2+vy^2)=0 := by linear_combination hl-hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)

/-- Cramer's rule identities used for the irrational-pin case. -/
theorem two_direction_center (x y vx vy wx wy r s : ℝ)
    (hv : 2*(x*vx+y*vy)=r) (hw : 2*(x*wx+y*wy)=s) :
    2*(vx*wy-vy*wx)*x=wy*r-vy*s ∧
      2*(vx*wy-vy*wx)*y=vx*s-wx*r := by
  constructor
  · linear_combination wy*hv-vy*hw
  · linear_combination vx*hw-wx*hv

/-- The transported mixed label is preserved by an exact unit rotation. -/
theorem transported_label (c s vx vy wx wy : ℚ) (h : c^2+s^2=1) :
    (c*(vx-wx)-s*(vy-wy))^2+(s*(vx-wx)+c*(vy-wy))^2 =
      (vx-wx)^2+(vy-wy)^2 := by
  calc
    _ = (c^2+s^2)*((vx-wx)^2+(vy-wy)^2) := by ring
    _ = _ := by rw [h, one_mul]

end Fleet661RationalPinEnergy
