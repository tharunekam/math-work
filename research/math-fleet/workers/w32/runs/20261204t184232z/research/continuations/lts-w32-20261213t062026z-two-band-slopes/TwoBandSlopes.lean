import Mathlib

namespace Fleet661

theorem twoBand_sum_product_swap {F : Type*} [Field F] (x y u v : F)
    (hs : x + y = u + v) (hp : x * y = u * v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hz : (x - u) * (x - v) = 0 := by
    calc
      (x - u) * (x - v) = x * x - x * (u + v) + u * v := by ring
      _ = x * x - x * (x + y) + x * y := by rw [← hs, ← hp]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hz with h | h
  · have he : x = u := sub_eq_zero.mp h
    left
    exact ⟨he, by rw [he] at hs; exact add_left_cancel hs⟩
  · have he : x = v := sub_eq_zero.mp h
    right
    exact ⟨he, by rw [he, add_comm u v] at hs; exact add_left_cancel hs⟩

theorem twoBand_slope_quadratic_expand {F : Type*} [Field F]
    (X Y C N l m : F) :
    Y - m * C + m^2 * X - (l - m)^2 * N =
      (X - N) * m^2 + (2 * l * N - C) * m + (Y - l^2 * N) := by
  ring

theorem twoBand_degenerate_slope_norm {F : Type*} [Field F]
    (X Y C N l : F) (hx : X = N) (hy : Y = l^2 * N)
    (hc : C = 2 * l * N) : Y - l * C + l^2 * X = 0 := by
  rw [hx, hy, hc]
  ring

theorem twoBand_fixed_pin_recovery {F : Type*} [Field F]
    (l m p u v t x : F) (hd : l ≠ m) (hp : p ≠ 0)
    (h1 : (l - m) * p * u = t - m * x)
    (h2 : (l - m) * p * v = t - m * x) : u = v := by
  have hz : (l - m) * p * (u - v) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact False.elim ((mul_ne_zero (sub_ne_zero.mpr hd) hp) h)
  · exact sub_eq_zero.mp h

theorem twoBand_quadratic_three_roots {F : Type*} [Field F]
    (a b c r s t : F) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : a*r^2+b*r+c=0) (hs : a*s^2+b*s+c=0)
    (ht : a*t^2+b*t+c=0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : (r-s)*(a*(r+s)+b)=0 := by linear_combination hr-hs
  have h2 : (r-t)*(a*(r+t)+b)=0 := by linear_combination hr-ht
  have e1 : a*(r+s)+b=0 :=
    (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrs)
  have e2 : a*(r+t)+b=0 :=
    (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hrt)
  have h3 : a*(s-t)=0 := by linear_combination e1-e2
  have ha : a=0 := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hst)
  have hb : b=0 := by simpa [ha] using e1
  have hc : c=0 := by simpa [ha,hb] using hr
  exact ⟨ha,hb,hc⟩

end Fleet661
