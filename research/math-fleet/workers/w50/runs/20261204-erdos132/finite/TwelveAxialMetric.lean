import PlanarGram
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

namespace Erdos132.TwelveAxial
open Erdos132.PlanarGram

abbrev Coord := ℤ × ℤ

def level (a b : Coord) : ℤ :=
  (a.1-b.1)^2+(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

noncomputable def put (o b c : Plane) (z : Coord) : Plane :=
  o+(z.1:ℝ) • (b-o)+(z.2:ℝ) • (c-o)

@[simp] theorem put_zero (o b c : Plane) : put o b c (0,0)=o := by
  simp [put]

@[simp] theorem put_first (o b c : Plane) : put o b c (1,0)=b := by
  simp [put] <;> abel

@[simp] theorem put_second (o b c : Plane) : put o b c (0,1)=c := by
  simp [put] <;> abel

theorem put_apply (o b c : Plane) (z : Coord) (i : Fin 2) :
    put o b c z i=o i+(z.1:ℝ)*(b i-o i)+(z.2:ℝ)*(c i-o i) := rfl

/-- Squared distances in the given equilateral frame are the axial form scaled
by its squared side length. The identity also holds for a collapsed frame. -/
theorem put_distance (o b c : Plane) {L : ℝ} (ob : sqDist o b=L) (oc : sqDist o c=L)
    (bc : sqDist b c=L) (u v : Coord) :
    sqDist (put o b c u) (put o b c v)=L*(level u v:ℝ) := by
  rw [sqDist_coords] at ob oc bc ⊢
  simp only [put_apply,level,Int.cast_add,Int.cast_pow,Int.cast_sub,Int.cast_mul]
  linear_combination
    (((u.1:ℝ)-(v.1:ℝ))^2+((u.1:ℝ)-(v.1:ℝ))*((u.2:ℝ)-(v.2:ℝ)))*ob +
    (((u.2:ℝ)-(v.2:ℝ))^2+((u.1:ℝ)-(v.1:ℝ))*((u.2:ℝ)-(v.2:ℝ)))*oc -
    (((u.1:ℝ)-(v.1:ℝ))*((u.2:ℝ)-(v.2:ℝ)))*bc

end Erdos132.TwelveAxial
#print axioms Erdos132.TwelveAxial.put_zero
#print axioms Erdos132.TwelveAxial.put_first
#print axioms Erdos132.TwelveAxial.put_second
#print axioms Erdos132.TwelveAxial.put_distance
