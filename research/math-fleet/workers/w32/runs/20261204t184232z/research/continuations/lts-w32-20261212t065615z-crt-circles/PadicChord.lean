import Mathlib

namespace Fleet661PadicChord

theorem step_cancel (x y u v s : ℤ) (hs : s ≠ 0)
    (h : (x+s*u)^2+(y+s*v)^2=x^2+y^2) :
    2*(x*u+y*v)+s*(u^2+v^2)=0 := by
  have hzero : s*(2*(x*u+y*v)+s*(u^2+v^2))=0 := by
    calc
      _ = (x+s*u)^2+(y+s*v)^2-(x^2+y^2) := by ring
      _ = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp hzero).resolve_left hs

theorem chord_factor (x y u v s : ℤ)
    (h : 2*(x*u+y*v)+s*(u^2+v^2)=0) :
    (u^2+v^2)*(4*x^2-s^2*(u^2+v^2)-4*s*y*v)=4*(x^2+y^2)*v^2 := by
  linear_combination (2*(x*u+y*v)-s*(u^2+v^2)-4*y*v)*h

theorem quotient_norm_dvd (x y u v s d a b : ℤ)
    (h : 2*(x*u+y*v)+s*(u^2+v^2)=0)
    (hn : d ∣ x^2+y^2)
    (hbez : a*(4*x^2-s^2*(u^2+v^2)-4*s*y*v)+b*d=1) :
    d ∣ u^2+v^2 := by
  obtain ⟨q,hq⟩ := hn
  refine ⟨4*a*q*v^2+b*(u^2+v^2), ?_⟩
  calc
    u^2+v^2 = (a*(4*x^2-s^2*(u^2+v^2)-4*s*y*v)+b*d)*(u^2+v^2) := by
      rw [hbez, one_mul]
    _ = a*((u^2+v^2)*(4*x^2-s^2*(u^2+v^2)-4*s*y*v))+b*d*(u^2+v^2) := by ring
    _ = d*(4*a*q*v^2+b*(u^2+v^2)) := by
      rw [chord_factor x y u v s h, hq]
      ring

theorem same_residue_chord_cube (x y u v p a b : ℤ)
    (hp : p ≠ 0) (hn : p ∣ x^2+y^2)
    (hbez : a*(4*x^2)+b*p=1)
    (heq : (x+p*u)^2+(y+p*v)^2=x^2+y^2) :
    p^3 ∣ (p*u)^2+(p*v)^2 := by
  have hb : a*(4*x^2-p^2*(u^2+v^2)-4*p*y*v)+
      (b+a*(p*(u^2+v^2)+4*y*v))*p=1 := by
    calc
      _ = a*(4*x^2)+b*p := by ring
      _ = 1 := hbez
  obtain ⟨w,hw⟩ := quotient_norm_dvd x y u v p p a
    (b+a*(p*(u^2+v^2)+4*y*v)) (step_cancel x y u v p hp heq) hn hb
  refine ⟨w, ?_⟩
  calc
    (p*u)^2+(p*v)^2 = p^2*(u^2+v^2) := by ring
    _ = p^3*w := by rw [hw]; ring

theorem two_nonzero_group_cost (a b : ℤ) :
    2*(3*a*(a-1)+3*b*(b-1))-3*(a+b)*(a+b-2)=3*(a-b)^2 := by
  ring

theorem mixed_residue_cost (a b : ℤ) :
    2*(2*a*(a-1)+3*b*(b-1)+2*a*b)-3*(a+b)*(a+b-2)=
      (a-b)^2+2*b^2+2*a := by
  ring

theorem mixed_residue_cost_lower (a b : ℤ) (ha : 0 ≤ a) :
    3*(a+b)*(a+b-2) ≤ 2*(2*a*(a-1)+3*b*(b-1)+2*a*b) := by
  have hh := mixed_residue_cost a b
  nlinarith [sq_nonneg (a-b), sq_nonneg b]

end Fleet661PadicChord
