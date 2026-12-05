import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.InnerRedCap

/-- The unit circle has two pins (u,s) and (u,-s) at the red distance
from (1,0), with their mutual chord at most one. A second blue neighbor
(x,y) in the unit disk at red distance from (u,s) is forced to have
squared distance exactly two from the opposite pin. -/
theorem two_red_cap {u s x y : ℝ}
    (unit : u^2+s^2=1) (short : 4*s^2≤1) (red : u<1/2)
    (disk : x^2+y^2≤1) (blue : (x-1)^2+y^2=1)
    (far : (x-u)^2+(y-s)^2=2-2*u) :
    (x-u)^2+(y+s)^2=2 ∧ 2<2-2*u := by
  have neg : u<0 := by
    by_contra! h
    nlinarith only [mul_nonneg h (show 0≤1/2-u by linarith),unit,short,red]
  have proj : u*x+s*y≤u := by nlinarith only [unit,far,disk]
  have capid : (x-u^2)^2+(y-u*s)^2 =
      x^2+y^2-2*u*(u*x+s*y)+u^2 := by
    linear_combination u^2*unit
  have cap : (x-u^2)^2+(y-u*s)^2≤ s^2 := by
    nlinarith only [capid, disk, unit,
      mul_nonneg (show 0≤ -u by linarith) (sub_nonneg.mpr proj)]
  have pin : (1-u^2)^2+(u*s)^2=s^2 := by
    linear_combination (u^2-1)*unit
  have para : (x-1)^2+y^2+(x+1-2*u^2)^2+(y-2*u*s)^2 =
      2*((x-u^2)^2+(y-u*s)^2)+2*((1-u^2)^2+(u*s)^2) := by ring
  have sx := sq_nonneg (x+1-2*u^2)
  have sy := sq_nonneg (y-2*u*s)
  have s4 : s^2=1/4 := by linarith
  have u4 : u^2=3/4 := by linarith
  have m1 : (x+1-2*u^2)^2=0 := by linarith
  have m2 : (y-2*u*s)^2=0 := by linarith
  have xx : x=1/2 := by
    have z := (sq_eq_zero_iff.mp m1)
    linarith
  have yy : y=2*u*s := by
    have z := (sq_eq_zero_iff.mp m2)
    linarith
  constructor
  · rw [xx,yy]
    calc
      (1/2-u)^2+(2*u*s+s)^2 = (1/2-u)^2+s^2*(2*u+1)^2 := by ring
      _ = 2 := by rw [s4]; nlinarith only [u4]
  · linarith

/-- A secondary blue neighbor of an equilateral outer pin determines a
single normalized longitudinal coordinate, strictly between 1/6 and 1/2.
The variable t is the signed transverse contribution to its farther chord. -/
theorem equilateral_location {x y t : ℝ}
    (rad : x^2+y^2=2*x) (disk : 2*x≤1)
    (far : 3*x+t=2) (transverse : t^2=3*y^2) :
    6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 := by
  have h : 6*x^2-9*x+2=0 := by
    linear_combination (3*rad+transverse+(2-3*x+t)*(-far))/2
  constructor
  · exact h
  constructor
  · nlinarith only [h,sq_nonneg x]
  · by_contra! hx
    have hx' : x=1/2 := by linarith
    rw [hx'] at h
    norm_num at h

theorem equilateral_unique {x z : ℝ} (hx : 6*x^2-9*x+2=0)
    (hz : 6*z^2-9*z+2=0) (a : x≤1/2) (b : z≤1/2) : x=z := by
  have eq : (x-z)*(6*(x+z)-9)=0 := by linear_combination hx-hz
  rcases mul_eq_zero.mp eq with h|h
  · linarith
  · linarith

end Erdos132.InnerRedCap

#print axioms Erdos132.InnerRedCap.two_red_cap
#print axioms Erdos132.InnerRedCap.equilateral_location
#print axioms Erdos132.InnerRedCap.equilateral_unique
