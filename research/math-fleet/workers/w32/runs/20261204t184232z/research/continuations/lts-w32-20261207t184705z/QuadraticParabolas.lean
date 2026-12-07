import Mathlib

namespace Fleet661

theorem quadratic_replica_expand (D q X Y x y t : ℝ) (hq : q^2 = D) :
    (X+q*x)^2+(Y+t+q*y)^2 =
      ((t+Y)^2+X^2+D*(x^2+y^2))+q*(2*y*(t+Y)+2*X*x) := by
  calc
    _ = ((t+Y)^2+X^2+q^2*(x^2+y^2))+q*(2*y*(t+Y)+2*X*x) := by ring
    _ = _ := by rw [hq]

theorem quadratic_replica_parabola (D X Y x y t : ℚ) :
    4*y^2*((t+Y)^2+X^2+D*(x^2+y^2)-(X^2+D*(x^2+y^2))) =
      (2*y*(t+Y)+2*X*x-2*X*x)^2 := by
  ring

theorem quadratic_replica_coeff_identity (D l m x y : ℚ) :
    (l*x-m*y)^2+D*(x^2+y^2)-2*l*((l*x-m*y)*x) =
      (D-l^2)*x^2+(D+m^2)*y^2 := by
  ring

theorem quadratic_replica_same_parabola_xsq (D l m x y u v : ℚ)
    (hD : D ≠ l^2) (hy : y^2 = v^2)
    (hxy : (l*x-m*y)*x = (l*u-m*v)*u)
    (hC : (l*x-m*y)^2+D*(x^2+y^2) =
      (l*u-m*v)^2+D*(u^2+v^2)) : x^2 = u^2 := by
  have h : (D-l^2)*(x^2-u^2) = 0 := by
    linear_combination hC - 2*l*hxy - (D+m^2)*hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hD))

theorem quadratic_replica_same_parabola_xy (l m x y u v : ℚ)
    (hm : m ≠ 0) (hx : x^2 = u^2)
    (hxy : (l*x-m*y)*x = (l*u-m*v)*u) : x*y = u*v := by
  have h : m*(x*y-u*v) = 0 := by
    linear_combination l*hx - hxy
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hm)

theorem quadratic_replica_three_roots (A B C x y z : ℚ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A*x^2+B*x+C = 0) (hy : A*y^2+B*y+C = 0)
    (hz : A*z^2+B*z+C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 : (x-y)*(A*(x+y)+B) = 0 := by
    linear_combination hx - hy
  have h2 : (x-z)*(A*(x+z)+B) = 0 := by
    linear_combination hx - hz
  have h3 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have h4 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have h5 : A*(y-z) = 0 := by linear_combination h3 - h4
  have hA := (mul_eq_zero.mp h5).resolve_right (sub_ne_zero.mpr hyz)
  have hB : B = 0 := by simpa [hA] using h3
  exact ⟨hA, hB, by simpa [hA,hB] using hx⟩

theorem quadratic_replica_crt_zero {R : Type*} [CommRing R]
    (D X Y x y s : R) (hs : 1+s^2 = 0)
    (ha : X+s*Y = 0) (hb : x+s*y = 0) :
    X^2+Y^2+D*(x^2+y^2) = 0 ∧ 2*(X*x+Y*y) = 0 := by
  constructor
  · calc
      _ = (X+s*Y)*(X-s*Y)+D*(x+s*y)*(x-s*y)+(1+s^2)*(Y^2+D*y^2) := by ring
      _ = 0 := by simp [ha,hb,hs]
  · calc
      _ = (X+s*Y)*(x-s*y)+(X-s*Y)*(x+s*y)+2*(1+s^2)*Y*y := by ring
      _ = 0 := by simp [ha,hb,hs]

end Fleet661
