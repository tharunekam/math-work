import Mathlib

namespace W9061577.Fiber1024

def f (x : ℤ) := x^3-x

theorem projection (r z : ℤ)
    (h : f (1024+r) + f (1024-r) + f z = 210768) :
    (1152*r)^2 = (-6*z)^3 - 36*(-6*z) - 463810499712 := by
  unfold f at h
  linear_combination 216*h

theorem short_chord (u w z h t l a b : ℚ)
    (hu : u*h=1) (he : (u+a*h+b*h^2)*t^2=1)
    (hl : (1-w*h)*t*l = -(1+z*h*t)) :
    (l^2-u-2*w)*(1-w*h)^2*t^2 =
      2*z*h*t+(a+3*w^2)*h*t^2+(b+z^2-2*w^3)*h^2*t^2 := by
  have hs : ((1-w*h)*t*l)^2=(1+z*h*t)^2 := by rw [hl]; ring
  linear_combination hs - he + (2*w-w^2*h)*t^2*hu

theorem incompatible (q k : ℤ) :
    (1152*(2*q+1))^2 ≠
      (13782+32768*k)^3-36*(13782+32768*k)-463810499712 := by
  have h₁ : (1152*(2*q+1))^2 = 32768*(162*q^2+162*q+40)+16384 := by ring
  have h₂ : (13782+32768*k)^3-36*(13782+32768*k)-463810499712 =
      32768*(65734578+569830536*k+3*13782*32768*k^2+32768^2*k^3) := by ring
  rw [h₁,h₂]
  omega

def count (p : ℕ) [NeZero p] : ℕ :=
  1+((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun v => v.2^2=v.1^3-36*v.1-463810499712)).card

theorem good_orders : count 5=3 ∧ count 11=17 ∧ count 13=18 := by decide +kernel

end W9061577.Fiber1024
