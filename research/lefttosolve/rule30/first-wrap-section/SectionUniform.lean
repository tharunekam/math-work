prelude
import SectionAlgebra

namespace Rule30SectionUniform
open Rule30BooleanCube (Bits Obs)

def same (n : Nat) (v w : Bits) : Prop := ∀i,i<n→v i=w i
def depends (n : Nat) (f : Bits→Nat) : Prop := ∀v w,same n v w→f v=f w

def pairSum (n : Nat) (f : Bits→Nat) (v : Bits) := f v+f (Rule30BooleanCube.flip v n)

def cubeSum : Nat→(Bits→Nat)→Bits→Nat
  | 0,f,v=>f v
  | n+1,f,v=>cubeSum n (pairSum n f) v

def triangular (T : Bits→Bits) : Prop :=
  ∀ n v,same (n+1) (T (Rule30BooleanCube.flip v n)) (Rule30BooleanCube.flip (T v) n)

private theorem pair_local (n : Nat) (f : Bits→Nat) (loc:depends (n+1) f) :
    depends n (pairSum n f) := by
  intro v w eq
  by_cases bit:v n=w n
  · have e:same (n+1) v w:=by
      intro i hi;by_cases z:i=n
      · subst i;exact bit
      · exact eq i (by omega)
    have h:same (n+1) (Rule30BooleanCube.flip v n) (Rule30BooleanCube.flip w n):=by
      intro i hi;simp only [Rule30BooleanCube.flip,e i hi]
    exact by unfold pairSum;rw [loc _ _ e,loc _ _ h]
  · have opp:v n= !(w n):=by cases h:v n <;> cases h':w n <;> simp_all
    have h:same (n+1) v (Rule30BooleanCube.flip w n):=by
      intro i hi;by_cases z:i=n
      · subst i;simp [Rule30BooleanCube.flip,opp]
      · simpa [Rule30BooleanCube.flip,z] using eq i (by omega)
    have h':same (n+1) (Rule30BooleanCube.flip v n) w:=by
      intro i hi;by_cases z:i=n
      · subst i;simp [Rule30BooleanCube.flip,opp]
      · simpa [Rule30BooleanCube.flip,z] using eq i (by omega)
    unfold pairSum;rw [loc _ _ h,loc _ _ h',Nat.add_comm]

/-- An invertible triangular bit map preserves every finite prefix average, exactly. -/
theorem invariant (T : Bits→Bits) (tri : triangular T) (n : Nat) (f : Bits→Nat)
    (loc : depends n f) (v : Bits) : cubeSum n (fun w=>f (T w)) v=cubeSum n f v := by
  induction n generalizing f with
  | zero => exact loc (T v) v (fun i h=>False.elim (by omega))
  | succ n ih =>
    rw [cubeSum,cubeSum]
    have eq:pairSum n (fun w=>f (T w))=(fun w=>pairSum n f (T w)):=by
      funext w;unfold pairSum;dsimp only;rw [loc _ _ (tri n w)]
    rw [eq];exact ih _ (pair_local n f loc)

variable {A B : Nat→Nat→Obs} (law:Rule30SectionAlgebra.Rule A B)
include law

private theorem prefix_agree (t : Nat) (n : Nat) (v w : Bits) (eq:same n v w) :
    ∀ i,i<n→A t i v=A t i w ∧ B t i v=B t i w := by
  induction t with
  | zero=>intro i hi;simp [law.a0,law.b0,eq i hi]
  | succ t ih=>
    intro i hi
    cases i with
    | zero=>simpa only [law.leftA,law.leftB] using ih 0 hi
    | succ i=>
      have old:=ih (i+1) hi
      have src:=ih i (by omega)
      have a:A (t+1) (i+1) v=A (t+1) (i+1) w:=by
        rw [law.stepA,law.stepA,old.1,src.1,src.2]
      exact ⟨a,by rw [law.stepB,law.stepB,old.2,a,src.2]⟩

theorem second_triangular (t:Nat) : triangular (fun v i=>B t i v) := by
  intro n v i hi
  by_cases z:i=n
  · subst i;simpa [Rule30BooleanCube.flip] using (Rule30SectionAlgebra.directed law v t n).2
  · have e:same n (Rule30BooleanCube.flip v n) v:=by intro j hj;simp [Rule30BooleanCube.flip,show j≠n by omega]
    simpa [Rule30BooleanCube.flip,z] using (prefix_agree law t n _ _ e i (by omega)).2

theorem second_fair (t n:Nat) (f:Bits→Nat) (loc:depends n f) (v:Bits) :
    cubeSum n (fun w=>f (fun i=>B t i w)) v=cubeSum n f v :=
  invariant _ (second_triangular law t) n f loc v

end Rule30SectionUniform
#print axioms Rule30SectionUniform.invariant
#print axioms Rule30SectionUniform.second_fair
