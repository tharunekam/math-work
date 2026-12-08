import PlanarGram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ObserverChordCriterion
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)

private theorem directions (x y a b u v : ℝ) (observer : x≠0 ∨ y≠0)
    (chord : a≠0 ∨ b≠0) (perp : x*a+y*b=0) :
    x*u+y*v=0 ↔ a*v-b*u=0 := by
  constructor
  · intro same
    rcases observer with hx | hy
    · apply (mul_eq_zero.mp (show x*(a*v-b*u)=0 by linear_combination v*perp-b*same)).resolve_left hx
    · apply (mul_eq_zero.mp (show y*(a*v-b*u)=0 by linear_combination a*same-u*perp)).resolve_left hy
  · intro cross
    rcases chord with ha | hb
    · apply (mul_eq_zero.mp (show a*(x*u+y*v)=0 by linear_combination u*perp+y*cross)).resolve_left ha
    · apply (mul_eq_zero.mp (show b*(x*u+y*v)=0 by linear_combination v*perp-x*cross)).resolve_left hb

private theorem delta_ne (p q : Plane) (diff : p≠q) : p 0 - q 0 ≠ 0 ∨ p 1 - q 1 ≠ 0 := by
  by_cases first : p 0 = q 0
  · right
    intro second
    apply diff
    ext i
    fin_cases i
    · exact first
    · exact sub_eq_zero.mp second
  · exact Or.inl (sub_ne_zero.mpr first)

noncomputable def mixed (a b u v : Plane) : ℝ := sqDist a v + sqDist b u - sqDist a u - sqDist b v

def cross (a b u v : Plane) : ℝ :=
  (b 0-a 0)*(v 1-u 1)-(b 1-a 1)*(v 0-u 0)

private theorem gram (a b u v : Plane) :
    4*sqDist a b*sqDist u v - (mixed a b u v)^2 = 4*(cross a b u v)^2 := by
  simp only [sqDist_coords,mixed,cross]
  ring

private theorem linear (o z a b : Plane) (circle : sqDist o a=sqDist o b) :
    sqDist z a=sqDist z b ↔ (z 0-o 0)*(b 0-a 0)+(z 1-o 1)*(b 1-a 1)=0 := by
  have delta : sqDist z a-sqDist z b - (sqDist o a-sqDist o b) =
      2*((z 0-o 0)*(b 0-a 0)+(z 1-o 1)*(b 1-a 1)) := by
    simp only [sqDist_coords]
    ring
  constructor <;> intro e <;> linarith only [circle,delta,e]

/-- On a circle, a noncentral observer equidistant from a pair of distinct
vertices is equidistant from another pair exactly when their chords are
parallel. The right side uses only measured squared distances. -/
theorem equal_radii_iff (o z a b u v : Plane) (noncentral : z≠o) (distinct : b≠a)
    (circleAB : sqDist o a=sqDist o b) (circleUV : sqDist o u=sqDist o v)
    (same : sqDist z a=sqDist z b) :
    sqDist z u=sqDist z v ↔ (mixed a b u v)^2=4*sqDist a b*sqDist u v := by
  have polar := (linear o z a b circleAB).mp same
  have det := gram a b u v
  have criterion := directions _ _ _ _ (v 0-u 0) (v 1-u 1)
    (delta_ne z o noncentral) (delta_ne b a distinct) polar
  rw [linear o z u v circleUV,criterion]
  change cross a b u v=0 ↔ _
  constructor
  · intro h
    rw [h] at det
    linarith only [det]
  · intro h
    have sq : (cross a b u v)^2=0 := by linarith only [h,det]
    exact (mul_self_eq_zero.mp (by simpa only [pow_two] using sq))

end Erdos132.ObserverChordCriterion

#print axioms Erdos132.ObserverChordCriterion.equal_radii_iff
