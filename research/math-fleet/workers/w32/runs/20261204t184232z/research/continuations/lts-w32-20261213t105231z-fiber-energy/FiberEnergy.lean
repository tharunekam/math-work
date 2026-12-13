import Mathlib

namespace Fleet661.FiberEnergy

theorem bisector_dot (x y u v g : ℤ) (hg : g ≠ 0)
    (h : x^2+y^2=(x-g*u)^2+(y-g*v)^2) :
    2*(x*u+y*v)=g*(u^2+v^2) := by
  have he : g*(2*(x*u+y*v)-g*(u^2+v^2))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hg)

theorem isotropic_perpendicular {F : Type*} [Field F] (x y u v : F)
    (hu : u ≠ 0) (hn : u^2+v^2=0) (hd : x*u+y*v=0) :
    x^2+y^2=0 := by
  have he : u^2*(x^2+y^2)=0 := by
    linear_combination (x*u-y*v)*hd+y^2*hn
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hu)

theorem primitive_parameter_dvd (q u v s t r z : ℤ)
    (hbez : u*r+v*z=1) (hx : q ∣ (s-t)*u) (hy : q ∣ (s-t)*v) :
    q ∣ s-t := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*r+b*z, ?_⟩
  linear_combination r*ha+z*hb-(s-t)*hbez

theorem two_tag_pair_budget (a b : ℝ) :
    ((a+b)*(a+b-1))/4-(a+b)/4 ≤
      (a*(a-1)+b*(b-1))/2 := by
  nlinarith [sq_nonneg (a-b)]

theorem weighted_energy_budget (T W N B L r : ℝ)
    (hlo : (T/2-N/4)*L ≤ W)
    (hhi : W ≤ T*(r-L/2)+B*L) :
    T*(L-r) ≤ (N/4+B)*L := by
  nlinarith only [hlo,hhi]

theorem palette_from_energy (n K T L gap : ℝ)
    (hn : 0<n) (hK : 0<K) (hgap : 0<gap)
    (hE : n^3 ≤ K*(n^2+2*T)) (hT : T*gap ≤ 3*n^2*L/4) :
    n*gap ≤ K*(gap+3*L/2) := by
  have hh := mul_le_mul_of_nonneg_right hE (le_of_lt hgap)
  have hhh := mul_le_mul_of_nonneg_left hT (le_of_lt hK)
  by_contra! h
  have hpos := mul_pos (pow_pos hn 2) (sub_pos.mpr h)
  nlinarith only [hh,hhh,hpos]

end Fleet661.FiberEnergy
