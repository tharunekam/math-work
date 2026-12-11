import Mathlib

namespace Fleet661

/-- Mixed dot product of two opposite Gaussian rotations. -/
theorem orbit_cross_dot {R : Type*} [CommRing R]
    (a b x y u v : R) :
    (a*x-b*y)*(a*u+b*v)+(a*y+b*x)*(a*v-b*u) =
      (a^2-b^2)*(x*u+y*v)+2*a*b*(x*v-y*u) := by
  ring

/-- The real trace of a Gaussian square. -/
theorem orbit_square_trace {R : Type*} [CommRing R] (a b : R) :
    (a^2-b^2)^2+(2*a*b)^2=(a^2+b^2)^2 := by
  ring

/-- Reduction of the largest differing autocorrelation digit. -/
theorem orbit_top_dvd (p q t a b u v : ℤ)
    (hq : q=p*u) (ht : t=1+p*v) (h : t*a+q*b=0) : p ∣ a := by
  refine ⟨-(v*a+u*b), ?_⟩
  linear_combination h-a*ht-b*hq

/-- An integer digit in the open interval between opposite moduli is unique. -/
theorem orbit_top_unique (p q t a b u v : ℤ)
    (hp : 0<p) (hq : q=p*u) (ht : t=1+p*v) (h : t*a+q*b=0)
    (hl : -p<a) (hu : a<p) : a=0 := by
  obtain ⟨j,hj⟩ := orbit_top_dvd p q t a b u v hq ht h
  rcases lt_trichotomy j 0 with hn | hz | hs
  · have hh : j ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hp)
    rw [mul_neg_one] at hm
    omega
  · simpa [hz] using hj
  · have hh : 1 ≤ j := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hp)
    rw [mul_one] at hm
    omega

end Fleet661
