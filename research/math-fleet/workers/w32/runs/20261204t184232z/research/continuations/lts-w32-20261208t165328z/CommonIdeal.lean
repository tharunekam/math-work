import Mathlib

namespace Fleet661

/-- Research-only: an isotropic nonzero direction has zero determinant with any perpendicular vector. -/
theorem collision_isotropic_perp {F : Type*} [Field F]
    (x y u v : F) (hm : u^2 + v^2 = 0)
    (hd : x*u + y*v = 0) : x*v - y*u = 0 := by
  have hs : (x*v-y*u)^2 = 0 := by
    calc
      (x*v-y*u)^2 = (x^2+y^2)*(u^2+v^2)-(x*u+y*v)^2 := by ring
      _ = 0 := by rw [hm, hd]; ring
  exact pow_eq_zero hs

/-- The midpoint norm identity at a bisector. -/
theorem collision_bisector_midpoint (x y u v r s g d e : ℤ)
    (hx : u-r = g*d) (hy : v-s = g*e)
    (h : (x-u)^2+(y-v)^2 = (x-r)^2+(y-s)^2) :
    2*g*(x*d+y*e) = u^2+v^2-r^2-s^2 := by
  have h1 : 2*(x*(u-r)+y*(v-s)) = u^2+v^2-r^2-s^2 := by nlinarith
  rw [hx,hy] at h1
  nlinarith

/-- Algebraic bound underlying the common-ideal threshold. -/
theorem collision_common_ideal_bound (Q G F T U : ℝ)
    (hQ : 0 < Q) (hG : 0 ≤ G) (hF : 0 ≤ F)
    (hT : 0 ≤ T) (hFU : F ≤ U)
    (hcover : Q ≤ G*F) (hsize : G^2 ≤ 4*Q*T) :
    Q ≤ 4*T*U^2 := by
  have h1 : Q*Q ≤ (G*F)*(G*F) :=
    mul_le_mul hcover hcover (le_of_lt hQ) (mul_nonneg hG hF)
  have h2 := mul_le_mul_of_nonneg_right hsize (sq_nonneg F)
  have h3 : Q ≤ 4*T*F^2 := by
    by_contra! hn
    have h4 := mul_pos hQ (sub_pos.mpr hn)
    nlinarith
  have hU : 0 ≤ U := le_trans hF hFU
  have h5 : F*F ≤ U*U := mul_le_mul hFU hFU hF hU
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4*T by positivity)
  nlinarith

end Fleet661
