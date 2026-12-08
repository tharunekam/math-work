import Mathlib

namespace Erdos132.ParallelSecondCopies

/-- For two distinct starts whose projections on the chord increase, the
larger crossed square is the diameter, and the smaller is at most the
second square. The projection is the unnormalized dot product with v. -/
theorem projection_window {q D T h : ℝ} (len : 0<T) (order : 0<h)
    (plus : q+T+2*h≤q ∨ q+T+2*h=D)
    (minus : q+T-2*h≤q ∨ q+T-2*h=D) :
    (D-q)/4≤h ∧ h<(D-q)/2 := by
  rcases plus with small|top
  · linarith only [small,len,order]
  · rcases minus with low|other
    · constructor <;> linarith only [top,low,len]
    · linarith only [top,other,order]

theorem excludes_three_levels {g x y z : ℝ} (xy : g/4≤y-x)
    (yz : g/4≤z-y) (xz : z-x<g/2) : False := by linarith only [xy,yz,xz]

/-- Two different diameter sites cannot have two common diameter partners.
Circle equality fixes the latter on the perpendicular bisector. Here the
centers are at (±w,0) and the two candidates at (0,±v). -/
theorem no_diameter_rectangle_of_contacts {w v D : ℝ}
    (positive : 0<D) (common : w^2+v^2=D^2)
    (centres : 4*w^2≤D^2) (partners : 4*v^2≤D^2) : False := by
  nlinarith only [common,centres,partners,sq_pos_of_pos positive]

/-- The six-site packet is unique after orienting the double starting level
on the left. The right endpoint is at (1+x,y). -/
theorem six_packet {t x y : ℝ} (side : 0<t)
    (low : (1+x)^2+(y+t/2)^2=1+t^2)
    (high : (1+x)^2+(y-t/2)^2=1+t^2) :
    y=0 ∧ (1+x)^2=1+3*t^2/4 := by
  have yz : y*t=0 := by nlinarith only [low,high]
  have zero := (mul_eq_zero.mp yz).resolve_right side.ne'
  refine ⟨zero,?_⟩
  rw [zero] at low
  nlinarith only [low]

theorem rectangle_smaller_distances {x t : ℝ} (side : 0<t) (cap : t≤1)
    (offset : 0<x) (law : (1+x)^2=1+3*t^2/4) :
    x^2+t^2/4<t^2 ∧ (1-x)^2+t^2/4<1 := by
  have tnorm : t^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr cap) (by linarith only [side] : 0≤1+t)]
  have xcap : x<1 := by nlinarith only [law,tnorm,sq_nonneg x]
  have xsmall := mul_pos offset (sub_pos.mpr xcap)
  constructor <;> nlinarith only [law,offset,xsmall]

/-- Every direction has at most three copies and the number of three-copy
directions is at most the number of diameters. -/
theorem total_bounds {s t u m : Nat} (third : u≤m) :
    s+2*t+3*u≤3*(s+t+u) ∧ s+2*t+3*u≤2*(s+t+u)+m := by omega

#print axioms projection_window
#print axioms excludes_three_levels
#print axioms no_diameter_rectangle_of_contacts
#print axioms six_packet
#print axioms rectangle_smaller_distances
#print axioms total_bounds
end Erdos132.ParallelSecondCopies
