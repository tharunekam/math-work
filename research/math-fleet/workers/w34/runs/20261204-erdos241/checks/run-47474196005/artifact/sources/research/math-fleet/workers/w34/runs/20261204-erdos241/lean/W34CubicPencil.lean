import Mathlib

/-! # Polynomial calculations for the opposite split-cubic pencil -/

namespace W34CubicPencil

variable {K : Type*} [Field K]

def mono (u v w t : K) := t^3 + u*t^2 + v*t + w

def disc (a b c : K) :=
  a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c

theorem square_obstruction (l a b c : K) :
    (2*l*a*b)^3 - 4*(l*a^2)*(2*l*a*b)*(l*(b^2+2*a*c)) +
      8*(l*a^2)^2*(2*l*b*c) = 0 := by ring

theorem coalesced_disc (a b c z : K) :
    disc (a+z) b c =
      -4*c*z^3 + (b^2-12*a*c)*z^2 +
      (2*a*b^2-12*a^2*c+18*b*c)*z + disc a b c := by
  unfold disc
  ring

def member (r s b c x : K) := (x-r) * ((x-s)^2 + b*(x-s) + c)

theorem cross_interpolation (u v w r s b e c d x : K) :
    (s-r) * (member r s b c x + member s r e d x - 2*mono u v w x) =
      (s-x) * ((r-s)*d-2*mono u v w r) +
      (x-r) * ((s-r)*c-2*mono u v w s) +
      (s-r)*(x-r)*(x-s)*(b+e-3*(r+s)-2*u) := by
  unfold member mono
  ring

theorem cross_sum {u v w r s b e c d : K} (hrs : s ≠ r)
    (hr : (r-s)*d = 2*mono u v w r)
    (hs : (s-r)*c = 2*mono u v w s)
    (he : b+e = 2*u+3*(r+s)) (x : K) :
    member r s b c x + member s r e d x = 2*mono u v w x := by
  have h := cross_interpolation u v w r s b e c d x
  have hz : b+e-3*(r+s)-2*u = 0 := by rw [he]; ring
  rw [hr, hs, hz] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (s-r) *
    (member r s b c x + member s r e d x - 2*mono u v w x) = 0 by
      simpa only [sub_self, mul_zero, add_zero] using h)).resolve_left
  exact sub_ne_zero.mpr hrs

theorem unique_third {a b y z z' m : K} (ha : y ≠ a) (hb : y ≠ b)
    (h : (y-a)*(y-b)*(y-z) = 2*m)
    (h' : (y-a)*(y-b)*(y-z') = 2*m) : z = z' := by
  have hprod := mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  have he := mul_left_cancel₀ hprod (h.trans h'.symm)
  linear_combination -he

end W34CubicPencil
