import Init

namespace Erdos132.FourDyadicSharp
open Lean.Grind
universe u
variable {R : Type u} [CommRing R]

def squared (a b c d : R) : R := (a-c)^2+(b-d)^2

/-- For A=(0,0), B=(4,0), C=(1,0), Y=(2u,2v) on the circle of radius 2,
the only moving squares are 20−16u and its quarter. -/
theorem squares (u v : R) (circle : u^2+v^2=1) :
    squared 0 0 4 0=(16:R) ∧ squared 0 0 1 0=(1:R) ∧
    squared 4 0 1 0=(9:R) ∧ squared 0 0 (2*u) (2*v)=4 ∧
    squared 4 0 (2*u) (2*v)=20-16*u ∧ squared 1 0 (2*u) (2*v)=5-4*u := by
  unfold squared
  grind

theorem same_chain (u v : R) (circle : u^2+v^2=1) :
    squared 4 0 (2*u) (2*v)=4*squared 1 0 (2*u) (2*v) := by
  obtain ⟨_,_,_,_,a,b⟩ := squares u v circle
  rw [a,b]
  grind

end Erdos132.FourDyadicSharp
#print axioms Erdos132.FourDyadicSharp.squares
#print axioms Erdos132.FourDyadicSharp.same_chain
