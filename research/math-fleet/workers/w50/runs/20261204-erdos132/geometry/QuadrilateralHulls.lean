import Mathlib

namespace Erdos132.QuadrilateralHulls
open Real

/-- Signed displacement of the inward equilateral apex of a 100 degree chord
of the unit circle, along the outward normal of the chord. -/
theorem signed_apex :
    cos (5*pi/18) - sqrt 3 * sin (5*pi/18) = -2*sin (pi/9) := by
  have h := Real.sin_sub (5*pi/18) (pi/6)
  rw [show 5*pi/18 - pi/6 = pi/9 by ring, Real.cos_pi_div_six,
    Real.sin_pi_div_six] at h
  linarith only [h]

theorem apex_chord_identity :
    4*sin (pi/9)*sin (5*pi/18) = sqrt 3 - 2*sin (pi/9) := by
  have h₁ := Real.cos_add (5*pi/18) (pi/9)
  have h₂ := Real.cos_sub (5*pi/18) (pi/9)
  rw [show 5*pi/18+pi/9 = pi/2-pi/9 by ring, Real.cos_pi_div_two_sub] at h₁
  rw [show 5*pi/18-pi/9 = pi/6 by ring, Real.cos_pi_div_six] at h₂
  linarith only [h₁,h₂]

/-- Two of the three proposed inward apices cannot belong to the
unit-diameter noncorner set, for either possible separating central angle. -/
theorem long_apices_separated :
    1 < 4*sin (pi/9)*sin (5*pi/18) ∧
    1 < 4*sin (pi/9)*sin (4*pi/9) := by
  have hp := Real.pi_pos
  have hs : (17/10:ℝ) < sqrt 3 := by
    by_contra! bad
    have bound := mul_self_le_mul_self (Real.sqrt_nonneg 3) bad
    nlinarith only [bound, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hsin := Real.sin_lt (show 0 < pi/9 by linarith only [hp])
  have small : 1 < 4*sin (pi/9)*sin (5*pi/18) := by
    rw [apex_chord_identity]
    linarith only [hs,hsin,Real.pi_lt_d2]
  have mono : sin (5*pi/18) ≤ sin (4*pi/9) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hp])
      (by linarith only [hp]) (by linarith only [hp])
  have pos : 0 < sin (pi/9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hp]) (by linarith only [hp])
  exact ⟨small,lt_of_lt_of_le small
    (mul_le_mul_of_nonneg_left mono (by positivity))⟩

/-- The general third-distance budget after removing every uncovered point
from the potential noncorner diameter endpoints. -/
theorem first_hull_density {n h a u j t m hh hc hu ii : Nat}
    (active : m≤a) (convex₁ : t≤h+m) (convex₂ : 3*t≤4*h)
    (contacts : h+u+1≤t+j)
    (corner_pairs : 3*hh+7*a≤10*h)
    (covered : hc≤2*h) (uncovered : hu≤h+u) (inside : ii+j≤2*a)
    (frequent : n<hh+hc+hu+ii) :
    9*(n+1)<59*h := by
  by_cases split : 3*a≤h <;> omega

/-- Arithmetic equality in the two-diagonal case with seventeen sites. -/
theorem seventeen_equality {t j q hh hc ii : Nat}
    (contacts : 6≤t+j) (hull : hh+t≤4) (crossing : hc≤8)
    (inner : ii+j≤8) (uncovered : q≤4) (frequent : 17<hh+hc+ii+q) :
    q=4 ∧ hh+t=4 ∧ t+j=6 ∧ hc=8 ∧ ii+j=8 := by omega

#print axioms signed_apex
#print axioms apex_chord_identity
#print axioms long_apices_separated
#print axioms first_hull_density
#print axioms seventeen_equality
end Erdos132.QuadrilateralHulls
