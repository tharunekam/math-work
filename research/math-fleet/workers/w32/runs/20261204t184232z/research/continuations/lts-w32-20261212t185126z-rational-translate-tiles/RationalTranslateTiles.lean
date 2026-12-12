import Mathlib

namespace Fleet661.RationalTranslateTiles

theorem norm_projection_identity (t s x y : ℤ) :
    t*t*(x*x+y*y) =
      (t*x+s*y)*(t*x-s*y)+(t*t+s*s)*y*y := by
  ring

theorem isotropic_orthogonal_norm_dvd (q t s x y : ℤ)
    (hn : q ∣ t*t+s*s) (hd : q ∣ t*x+s*y)
    (hu : ∃ c d : ℤ, c*t*t+d*q=1) :
    q ∣ x*x+y*y := by
  obtain ⟨k, hk⟩ := hn
  obtain ⟨l, hl⟩ := hd
  obtain ⟨c, d, hcd⟩ := hu
  refine ⟨c*(l*(t*x-s*y)+k*y*y)+d*(x*x+y*y), ?_⟩
  calc
    x*x+y*y = (c*t*t+d*q)*(x*x+y*y) := by rw [hcd, one_mul]
    _ = c*((t*x+s*y)*(t*x-s*y)+(t*t+s*s)*y*y)+d*q*(x*x+y*y) := by ring
    _ = q*(c*(l*(t*x-s*y)+k*y*y)+d*(x*x+y*y)) := by rw [hk, hl]; ring

theorem cancel_two_from_dvd (q z c d : ℤ)
    (h : 2*c+q*d=1) (hz : q ∣ 2*z) : q ∣ z := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨c*k+d*z, ?_⟩
  calc
    z = (2*c+q*d)*z := by rw [h, one_mul]
    _ = c*(2*z)+q*d*z := by ring
    _ = q*(c*k+d*z) := by rw [hk]; ring

theorem equal_translate_labels_dvd_projection (q t s x y u v : ℤ)
    (h : q*(x*x+y*y)-2*(t*x+s*y) =
      q*(u*u+v*v)-2*(t*u+s*v)) :
    q ∣ 2*(t*(x-u)+s*(y-v)) := by
  refine ⟨(x*x+y*y)-(u*u+v*v), ?_⟩
  linear_combination -h

theorem norm_numerator_difference (q t s x y u v : ℤ) :
    ((t-q*x)^2+(s-q*y)^2)-((t-q*u)^2+(s-q*v)^2) =
      q*(q*((x*x+y*y)-(u*u+v*v))-2*(t*(x-u)+s*(y-v))) := by
  ring

end Fleet661.RationalTranslateTiles
