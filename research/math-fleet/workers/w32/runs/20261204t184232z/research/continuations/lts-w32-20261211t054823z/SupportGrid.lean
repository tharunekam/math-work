import Mathlib

namespace Fleet661

/-- Over a residue ring, an isotropic pin with a unit coordinate forces an orthogonal secant to be isotropic. -/
theorem supportSecant_norm_zero {R : Type*} [CommRing R]
    (a d u v e : R) (hd : e*d=1) (hn : a^2+d^2=0)
    (ho : a*u+d*v=0) : u^2+v^2=0 := by
  have h : d^2*(u^2+v^2) =
      (a^2+d^2)*u^2+(d*v-a*u)*(a*u+d*v) := by ring
  rw [hn,ho] at h
  have h0 : d^2*(u^2+v^2)=0 := by simpa using h
  calc
    u^2+v^2 = (e*d)^2*(u^2+v^2) := by rw [hd]; ring
    _ = e^2*(d^2*(u^2+v^2)) := by ring
    _ = 0 := by rw [h0]; ring

/-- Exact equal-distance equation after cancellation of the rational scale and primitive secant gcd. -/
theorem supportSecant_bisector (Q g a d x y x' y' u v : ℤ)
    (hQ : Q≠0) (hg : g≠0)
    (hx : x-x'=g*u) (hy : y-y'=g*v)
    (he : (a-Q*x)^2+(d-Q*y)^2=(a-Q*x')^2+(d-Q*y')^2) :
    2*(a*u+d*v)=Q*((x+x')*u+(y+y')*v) := by
  have hf : Q*g*(2*(a*u+d*v)-Q*((x+x')*u+(y+y')*v))=0 := by
    linear_combination -he-Q*(2*a-Q*(x+x'))*hx-Q*(2*d-Q*(y+y'))*hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (mul_ne_zero hQ hg))

/-- A common rational support gives an additional secant radius cost. -/
theorem supportSecant_radius_cost (Q R U X : ℝ)
    (h1 : Q*R≤U) (h2 : R^2*U≤4*X^2) :
    Q*R^3≤4*X^2 := by
  calc
    Q*R^3 = R^2*(Q*R) := by ring
    _ ≤ R^2*U := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    _ ≤ 4*X^2 := h2

/-- Local rectangular groups along a primitive Gaussian direction have the exact same norm polynomial. -/
theorem supportGrid_norm_identity {R : Type*} [CommRing R]
    (Q s c j k u v a b : R) :
    (Q*(a+s*c*u)-k*v-Q*(a+s*j*u))^2+
      (Q*(b+s*c*v)+k*u-Q*(b+s*j*v))^2 =
      (u^2+v^2)*((Q*s*(c-j))^2+k^2) := by
  ring

/-- For three heights the common divisor of the normalized labels divides the second difference. -/
theorem supportGrid_second_difference (R x k w : ℤ) :
    R*(x^2+(k+2*w)^2)-2*R*(x^2+(k+w)^2)+R*(x^2+k^2)=
      2*R*w^2 := by
  ring

/-- The same primitive direction is compatible with only one isotropic orientation. -/
theorem supportSecant_unique_root {F : Type*} [Field F]
    (a d b e u v : F) (hv : v≠0)
    (h₁ : d*u=a*v) (h₂ : e*u=b*v) : a*e=b*d := by
  have h : v*(a*e-b*d)=0 := by
    linear_combination d*h₂-e*h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hv)

end Fleet661
