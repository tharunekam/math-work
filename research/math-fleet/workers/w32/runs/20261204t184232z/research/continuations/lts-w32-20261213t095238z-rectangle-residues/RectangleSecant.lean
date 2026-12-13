import Mathlib

namespace Fleet661.RectangleSecant

theorem dot_dvd_of_circle
    (q x y u v r s : ℤ)
    (h : 2 * (x*u+y*v) = q*(u^2+v^2))
    (hb : 2*r+q*s = 1) :
    q ∣ x*u+y*v := by
  refine ⟨r*(u^2+v^2)+s*(x*u+y*v), ?_⟩
  linear_combination r*h - (x*u+y*v)*hb

theorem multiplied_norm_dvd
    (q x y u v : ℤ)
    (hn : q ∣ x^2+y^2)
    (hd : q ∣ x*u+y*v) :
    q ∣ x^2*(u^2+v^2) := by
  obtain ⟨c,hc⟩ := hn
  obtain ⟨d,hd⟩ := hd
  refine ⟨d*(x*u-y*v)+c*v^2, ?_⟩
  linear_combination (x*u-y*v)*hd + v^2*hc

theorem norm_dvd_cancel
    (q x u v r s : ℤ)
    (h : q ∣ x^2*(u^2+v^2))
    (hb : x^2*r+q*s = 1) :
    q ∣ u^2+v^2 := by
  obtain ⟨c,hc⟩ := h
  refine ⟨r*c+s*(u^2+v^2), ?_⟩
  linear_combination r*hc - (u^2+v^2)*hb

theorem cubic_secant
    (q x y u v r s t w : ℤ)
    (hc : 2*(x*u+y*v) = q*(u^2+v^2))
    (hn : q ∣ x^2+y^2)
    (hb : 2*r+q*s = 1)
    (hx : x^2*t+q*w = 1) :
    q^3 ∣ (q*u)^2+(q*v)^2 := by
  have hdot := dot_dvd_of_circle q x y u v r s hc hb
  have hmul := multiplied_norm_dvd q x y u v hn hdot
  obtain ⟨c,h⟩ := norm_dvd_cancel q x u v t w hmul hx
  refine ⟨c, ?_⟩
  linear_combination q^2*h

theorem two_class_cut (a b : ℤ) :
    4*a*b ≤ (a+b)^2 := by
  nlinarith [sq_nonneg (a-b)]

end Fleet661.RectangleSecant
