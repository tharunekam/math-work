import Mathlib

namespace Fleet661

theorem reciprocalAnchor_dot_det_identity (a b x y : ℤ) :
    (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by
  ring

theorem reciprocalAnchor_det_sign (a b x y u v : ℤ)
    (hd : a*x+b*y = a*u+b*v)
    (hn : x^2+y^2 = u^2+v^2) :
    a*y-b*x = a*v-b*u ∨ a*y-b*x = -(a*v-b*u) := by
  have h1 := reciprocalAnchor_dot_det_identity a b x y
  have h2 := reciprocalAnchor_dot_det_identity a b u v
  rw [hd, hn] at h1
  have hs : (a*y-b*x)^2 = (a*v-b*u)^2 := by linarith
  have hf : ((a*y-b*x)-(a*v-b*u))*((a*y-b*x)+(a*v-b*u)) = 0 := by
    calc
      _ = (a*y-b*x)^2 - (a*v-b*u)^2 := by ring
      _ = 0 := by rw [hs, sub_self]
  rcases mul_eq_zero.mp hf with h | h
  · left
    linarith
  · right
    linarith

theorem reciprocalAnchor_dot_det_injective (a b x y u v : ℤ)
    (ha : a^2+b^2 ≠ 0)
    (hd : a*x+b*y = a*u+b*v)
    (ht : a*y-b*x = a*v-b*u) : x = u ∧ y = v := by
  have hx : (a^2+b^2)*(x-u) = 0 := by
    calc
      _ = a*((a*x+b*y)-(a*u+b*v))-b*((a*y-b*x)-(a*v-b*u)) := by ring
      _ = 0 := by simp [hd, ht]
  have hy : (a^2+b^2)*(y-v) = 0 := by
    calc
      _ = b*((a*x+b*y)-(a*u+b*v))+a*((a*y-b*x)-(a*v-b*u)) := by ring
      _ = 0 := by simp [hd, ht]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left ha),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left ha)⟩

theorem reciprocalAnchor_actual_resonance :
    (-263 : ℤ)^2 + (-553)^2 = (-433)^2 + (-433)^2 := by
  norm_num

end Fleet661
