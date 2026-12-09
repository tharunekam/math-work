module
prelude
public import Init.Grind
public import Init.Tactics
@[expose] public section
namespace Erdos132.ParallelProgression
variable {R : Type} [Lean.Grind.CommRing R]
def radius (x y a b : R) : R := 2*((x-a)^2+(y-b)^2)
def pinHeight (d v : R) : R := d^2+v^2
def horizontal (x y : R) : R := radius x y (-1) 0-radius x y 1 0
def vertical (x y d v : R) : R :=
  4*pinHeight d v+2*(radius x y 0 0-radius x y d v)-d*horizontal x y
theorem row_recurrence (x y a b : R) :
    radius x y (a-1) b+radius x y (a+1) b-2*radius x y a b=4 := by
  unfold radius
  grind
theorem horizontal_projection (x y : R) : horizontal x y=8*x := by
  unfold horizontal radius
  grind
theorem vertical_projection (x y d v : R) : vertical x y d v=8*v*y := by
  unfold vertical horizontal radius pinHeight
  grind
theorem slope_compatibility (x y d v : R) :
    horizontal x y-(radius x y (d-1) v-radius x y (d+1) v)=8*d := by
  unfold horizontal radius
  grind
theorem radial_cubic (x y d v : R) :
    (pinHeight d v-d^2)*((horizontal x y)^2-32*radius x y 0 0)
      +(vertical x y d v)^2=0 := by
  rw [horizontal_projection, vertical_projection]
  unfold radius pinHeight
  grind
end Erdos132.ParallelProgression
#print axioms Erdos132.ParallelProgression.row_recurrence
#print axioms Erdos132.ParallelProgression.horizontal_projection
#print axioms Erdos132.ParallelProgression.vertical_projection
#print axioms Erdos132.ParallelProgression.slope_compatibility
#print axioms Erdos132.ParallelProgression.radial_cubic
