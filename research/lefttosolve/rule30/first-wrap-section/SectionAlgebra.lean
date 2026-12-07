prelude
import BooleanCubeParity

namespace Rule30SectionAlgebra
open Rule30BooleanCube (Bits Obs flip diff cube)

/-- A triangular first/second Boolean track, with the second bit initially free at each site. -/
structure Rule (A B : Nat→Nat→Obs) : Prop where
  a0 : ∀ i v,A 0 i v=false
  b0 : ∀ i v,B 0 i v=v i
  leftA : ∀ t v,A (t+1) 0 v=A t 0 v
  leftB : ∀ t v,B (t+1) 0 v=B t 0 v
  stepA : ∀ t i v,A (t+1) (i+1) v=(A t (i+1) v ^^ (B t i v || A t i v))
  stepB : ∀ t i v,B (t+1) (i+1) v=(B t (i+1) v ^^ (A (t+1) (i+1) v || B t i v))

variable {A B : Nat→Nat→Obs} (law : Rule A B)
include law

private theorem before (v : Bits) (t i k : Nat) (lt:i<k) :
    A t i (flip v k)=A t i v ∧ B t i (flip v k)=B t i v := by
  induction t generalizing i with
  | zero=>simp [law.a0,law.b0,Rule30BooleanCube.flip,show i≠k by omega]
  | succ t ih=>
    cases i with
    | zero=>simpa only [law.leftA,law.leftB] using ih 0 lt
    | succ i=>
      have old:=ih (i+1) lt
      have src:=ih i (by omega)
      have a:A (t+1) (i+1) (flip v k)=A (t+1) (i+1) v:=by
        rw [law.stepA,law.stepA,old.1,src.1,src.2]
      exact ⟨a,by rw [law.stepB,law.stepB,old.2,a,src.2]⟩

theorem directed (v : Bits) (t i : Nat) :
    A t i (flip v i)=A t i v ∧ B t i (flip v i)= !(B t i v) := by
  induction t with
  | zero=>simp [law.a0,law.b0,Rule30BooleanCube.flip]
  | succ t ih=>
    cases i with
    | zero=>
      simpa only [law.leftA,law.leftB] using ih
    | succ i=>
      have prior:=before law v t i (i+1) (by omega)
      have a:A (t+1) (i+1) (flip v (i+1))=A (t+1) (i+1) v:=by
        rw [law.stepA,law.stepA,ih.1,prior.1,prior.2]
      refine ⟨a,?_⟩
      rw [law.stepB,law.stepB,ih.2,a,prior.2]
      cases B t (i+1) v <;> cases A (t+1) (i+1) v <;> cases B t i v <;> rfl

private theorem far (v : Bits) (t i j : Nat) (lt : j+t<i) :
    A t i (flip v j)=A t i v ∧ B t i (flip v j)=B t i v := by
  induction t generalizing i with
  | zero=>simp [law.a0,law.b0,Rule30BooleanCube.flip,show i≠j by omega]
  | succ t ih=>
    cases i with
    | zero=>omega
    | succ i=>
      have src:=ih i (by omega)
      have old:=ih (i+1) (by omega)
      have a:A (t+1) (i+1) (flip v j)=A (t+1) (i+1) v:=by
        rw [law.stepA,law.stepA,old.1,src.1,src.2]
      exact ⟨a,by rw [law.stepB,law.stepB,old.2,a,src.2]⟩

omit law in
private theorem xor_or (x y b a : Bool) :
    ((x ^^ (b || a)) ^^ (y ^^ ((!b) || a)))=((x ^^ y) ^^ !a) := by
  cases x <;> cases y <;> cases b <;> cases a <;> rfl

/-- Flipping the rightmost input makes a new change exactly when the first
track immediately to the west is white. -/
theorem derivative (t i : Nat) :
    diff (A (t+1) (i+1)) i=(fun v=>diff (A t (i+1)) i v ^^ !A t i v) := by
  funext v
  unfold diff
  rw [law.stepA,law.stepA,(directed law v t i).1,(directed law v t i).2]
  exact xor_or _ _ _ _

/-- The full Boolean derivative on all d consecutive free second-track bits is
one at every positive lag d. Equivalently, the d-input first-track truth table
has odd Hamming weight and algebraic degree exactly d. -/
theorem full (n j : Nat) :
    cube j (n+1) (A (n+1) (j+(n+1)))=(fun _=>true) := by
  induction n with
  | zero=>
    change diff (A 1 (j+1)) j=(fun _=>true)
    rw [derivative law 0 j]
    funext v; simp [diff,law.a0]
  | succ n ih=>
    let t:=n+1
    let k:=j+t
    change cube j t (diff (A (t+1) (k+1)) k)=(fun _=>true)
    rw [derivative law,Rule30BooleanCube.linear]
    have vzero: cube j t (diff (A t (k+1)) k)=(fun _=>false) := by
      apply Rule30BooleanCube.unused_first j n
      intro v
      unfold diff
      have lo:j+t<k+1:=by dsimp only [k];omega
      rw [(far law v t (k+1) j lo).1,Rule30BooleanCube.commute,(far law (flip v k) t (k+1) j lo).1]
    rw [vzero,Rule30BooleanCube.complement j n (A t k)]
    change (fun v=>false ^^ cube j (n+1) (A (n+1) (j+(n+1))) v)=(fun _=>true)
    rw [ih]
    rfl

end Rule30SectionAlgebra
#print axioms Rule30SectionAlgebra.directed
#print axioms Rule30SectionAlgebra.derivative
#print axioms Rule30SectionAlgebra.full
