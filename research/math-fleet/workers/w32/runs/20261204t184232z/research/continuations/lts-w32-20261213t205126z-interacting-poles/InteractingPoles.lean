import Mathlib

namespace W32InteractingPoles

def u1 (x : ℤ) : ℤ := 2*x^3-3356*x-27864
def v1 (x : ℤ) : ℤ := 2*x^2+403*x+3346
def u2 (x : ℤ) : ℤ := 2*x^3+4152*x-42880
def v2 (x : ℤ) : ℤ := 2*x^2+403*x-4162

def q0 (x : ℤ) : ℤ := (x+1)*(x-1)
def q1 (x : ℤ) : ℤ := (x+2)*(x-2)
def q2 (x : ℤ) : ℤ := (x+10)*(x-12)
def q3 (x : ℤ) : ℤ := (x+16)*(x-18)

theorem real_interpolation (x e f : ℤ) :
    168*(u1 x*u2 x-e*f*v1 x*v2 x) =
      (-1936032-22568*e*f)*q1 x*q2 x*q3 x +
      (1935360+22568*e*f)*q0 x*q2 x*q3 x +
      (33600+407*e*f)*q0 x*q1 x*q3 x +
      (-32256-407*e*f)*q0 x*q1 x*q2 x := by
  unfold u1 u2 v1 v2 q0 q1 q2 q3
  ring

theorem imag_interpolation (x e f : ℤ) :
    168*(e*v1 x*u2 x+f*u1 x*v2 x) =
      (232624*e-187824*f)*q1 x*q2 x*q3 x +
      (-232960*e+187488*f)*q0 x*q2 x*q3 x +
      (-4400*e+3108*f)*q0 x*q1 x*q3 x +
      (4736*e-2772*f)*q0 x*q1 x*q2 x := by
  unfold u1 u2 v1 v2 q0 q1 q2 q3
  ring

theorem anchor_phase_equalities :
    u1 (-1)*v1 1=u1 1*v1 (-1) ∧
    u1 (-2)*v1 2=u1 2*v1 (-2) ∧
    u1 (-10)*v1 12=u1 12*v1 (-10) ∧
    u1 (-16)*v1 18=u1 18*v1 (-16) ∧
    u2 (-1)*v2 1=u2 1*v2 (-1) ∧
    u2 (-2)*v2 2=u2 2*v2 (-2) ∧
    u2 (-10)*v2 12=u2 12*v2 (-10) ∧
    u2 (-16)*v2 18=u2 18*v2 (-16) := by
  norm_num [u1,v1,u2,v2]

theorem norm_switch (a b c d : ℤ) :
    (a*c-b*d)^2+(b*c+a*d)^2 =
      (a*c+b*d)^2+(b*c-a*d)^2 := by ring

theorem reflection_subtraction (x y a b r s : ℝ) :
    (x+r*a)^2+(y+r*b)^2-((x+s*a)^2+(y+s*b)^2) =
      (r-s)*(2*(x*a+y*b)+(r+s)*(a^2+b^2)) := by ring

theorem reflection_dot_lock (x y a b x' y' a' b' r s : ℝ)
    (hrs : r ≠ s) (hn : a^2+b^2=a'^2+b'^2)
    (h : (x+r*a)^2+(y+r*b)^2-((x+s*a)^2+(y+s*b)^2) =
      (x'+r*a')^2+(y'+r*b')^2-((x'+s*a')^2+(y'+s*b')^2)) :
    x*a+y*b=x'*a'+y'*b' := by
  rw [reflection_subtraction, reflection_subtraction, hn] at h
  have hh : r-s ≠ 0 := sub_ne_zero.mpr hrs
  have hp := mul_left_cancel₀ hh h
  linarith


theorem two_center_partial_fraction_numerator (x ci cj di dj : ℝ) :
    (2*(cj-ci)*x+(dj-di)-4*ci*(cj-ci))*(x^2-2*cj*x+dj) +
    (-2*(cj-ci)*x+4*cj*(cj-ci)-(dj-di))*(x^2-2*ci*x+di) =
    (dj-di)^2-4*ci*(cj-ci)*(dj-di)+4*(cj-ci)^2*di := by ring

theorem one_bridge_energy_factor (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1/4) :
    t+2*((2+t)^2/9-t) ≤ 8/9 := by
  nlinarith [mul_nonneg ht (show 0 ≤ 1-2*t by linarith)]

end W32InteractingPoles
