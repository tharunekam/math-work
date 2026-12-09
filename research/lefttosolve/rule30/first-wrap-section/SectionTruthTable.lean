prelude
import SectionDegree

namespace Rule30SectionTruthTable
open Rule30BooleanCube (Bits Obs diff cube)
open Rule30SectionDegree (A)

def bitWeight (b : Bool) : Nat := if b then 1 else 0

/-- Number of true outputs when each specified bit is either kept or flipped. -/
def population (j : Nat) : Nat → Obs → Bits → Nat
  | 0,F,v=>bitWeight (F v)
  | n+1,F,v=>population j n F v+population j n F (Rule30BooleanCube.flip v (j+n))

private theorem move (j n k : Nat) (F : Obs) (v : Bits) :
    cube j n (fun w=>F (Rule30BooleanCube.flip w k)) v=cube j n F (Rule30BooleanCube.flip v k) := by
  induction n generalizing F v with
  | zero=>rfl
  | succ n ih=>
    rw [cube,cube]
    have eq:diff (fun w=>F (Rule30BooleanCube.flip w k)) (j+n)=
        (fun w=>diff F (j+n) (Rule30BooleanCube.flip w k)):=by
      funext w;unfold diff
      rw [Rule30BooleanCube.commute w k (j+n)]
    rw [eq,ih]

private theorem parity (j n : Nat) (F : Obs) (v : Bits) :
    population j n F v % 2=bitWeight (cube j n F v) := by
  induction n generalizing F v with
  | zero=>cases h:F v <;> simp [population,cube,bitWeight,h]
  | succ n ih=>
    rw [population,Nat.add_mod,ih,ih,cube]
    have eq: diff F (j+n) = (fun w=>F w ^^ F (Rule30BooleanCube.flip w (j+n))):=rfl
    rw [eq,Rule30BooleanCube.linear]
    dsimp only
    rw [move]
    cases cube j n F v <;> cases cube j n F (Rule30BooleanCube.flip v (j+n)) <;> decide

/-- Each genuine all-white-section lag has an odd number of local patterns
forcing the terminal first bit black. The unrestricted temporal lag is d=n+1. -/
theorem odd_population (n j : Nat) (v : Bits) :
    population j (n+1) (A (n+1) (j+(n+1))) v % 2 = 1 := by
  rw [parity,Rule30SectionDegree.full];rfl

private theorem paircost (a b c x y : Bool)
    (toggle : (x ^^ y)=((a ^^ b) ^^ !c)) :
    1≤bitWeight c+(bitWeight a+bitWeight b)+(bitWeight x+bitWeight y) := by
  cases c <;> cases a <;> cases b <;> cases x <;> cases y <;> simp_all [bitWeight]

/-- The first-track response at a site, and the two alternative eastern-site
responses at two successive lags, cannot all be white. -/
theorem consecutive (t i : Nat) (v : Bits) :
    1≤bitWeight (A t i v)+
        (bitWeight (A t (i+1) v)+bitWeight (A t (i+1) (Rule30BooleanCube.flip v i)))+
        (bitWeight (A (t+1) (i+1) v)+bitWeight (A (t+1) (i+1) (Rule30BooleanCube.flip v i))) :=
  paircost _ _ _ _ _ (congrFun (Rule30SectionDegree.derivative t i) v)

end Rule30SectionTruthTable
#print axioms Rule30SectionTruthTable.odd_population
#print axioms Rule30SectionTruthTable.consecutive
