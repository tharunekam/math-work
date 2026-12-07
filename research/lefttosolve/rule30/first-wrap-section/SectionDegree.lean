prelude
import SectionAlgebra
import DiagonalOrigin

namespace Rule30SectionDegree
open Rule30BooleanCube (Bits Obs flip diff cube)
open Rule30DiagonalReturn (Profile run step same)

def profile (v : Bits) : Profile := (fun _=>false,v)
def A (t i : Nat) : Obs := fun v=>(run t (profile v)).1 i
def B (t i : Nat) : Obs := fun v=>(run t (profile v)).2 i

private theorem stepA (t i : Nat) (v : Bits) :
    A (t+1) (i+1) v=(A t (i+1) v ^^ (B t i v || A t i v)) := by
  unfold A B;rw [Rule30DiagonalOrigin.advance];rfl

private theorem stepB (t i : Nat) (v : Bits) :
    B (t+1) (i+1) v=(B t (i+1) v ^^ (A (t+1) (i+1) v || B t i v)) := by
  unfold A B;rw [Rule30DiagonalOrigin.advance];rfl

theorem law : Rule30SectionAlgebra.Rule A B where
  a0 := fun _ _=>rfl
  b0 := fun _ _=>rfl
  leftA := by intro t v;unfold A;rw [Rule30DiagonalOrigin.advance];rfl
  leftB := by intro t v;unfold B;rw [Rule30DiagonalOrigin.advance];rfl
  stepA := stepA
  stepB := stepB

theorem directed (v : Bits) (t i : Nat) :
    A t i (flip v i)=A t i v ∧ B t i (flip v i)= !(B t i v) := Rule30SectionAlgebra.directed law v t i

theorem derivative (t i : Nat) :
    diff (A (t+1) (i+1)) i=(fun v=>diff (A t (i+1)) i v ^^ !A t i v) :=
  Rule30SectionAlgebra.derivative law t i

theorem full (n j : Nat) :
    cube j (n+1) (A (n+1) (j+(n+1)))=(fun _=>true) :=
  Rule30SectionAlgebra.full law n j

end Rule30SectionDegree
#print axioms Rule30SectionDegree.directed
#print axioms Rule30SectionDegree.derivative
#print axioms Rule30SectionDegree.full
