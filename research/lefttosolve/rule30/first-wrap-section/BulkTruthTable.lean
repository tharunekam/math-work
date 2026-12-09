prelude
import SectionLagComparison

namespace Rule30BulkTruthTable
open Rule30BooleanCube (Bits)
open Rule30SectionUniform (cubeSum pairSum depends)
open Rule30SectionDegree (A profile)
open Rule30SectionTruthTable (bitWeight)
open Rule30DiagonalReturn (Profile run step newOdd newEven)
open Rule30SectionLagComparison (cube_add patch)

def blank : Bits := fun _=>false
def shift (l : Nat) (v : Bits) : Bits := fun i=>v (l+i)
def move (l : Nat) (p : Profile) : Profile := (shift l p.1,shift l p.2)

private theorem translated (t l : Nat) (p : Profile) (j : Nat) :
    (run t p).1 (l+(j+t))=(run t (move l p)).1 (j+t) ∧
    (run t p).2 (l+(j+t))=(run t (move l p)).2 (j+t) := by
  induction t generalizing j with
  | zero=>exact ⟨rfl,rfl⟩
  | succ t ih=>
    have x:=ih j
    have y:=ih (j+1)
    rw [show j+1+t=j+t+1 by omega,show l+(j+t+1)=l+(j+t)+1 by omega] at y
    rw [show l+(j+(t+1))=l+(j+t)+1 by omega,show j+(t+1)=j+t+1 by omega,Rule30DiagonalOrigin.advance,Rule30DiagonalOrigin.advance]
    simp only [step,newOdd,newEven,x.1,x.2,y.1,y.2,and_self]

private theorem shifted (t l : Nat) (v : Bits) : A t (l+t) v=A t t (shift l v) := by
  have e:=(translated t l (profile v) 0).1
  rw [Nat.zero_add] at e
  exact e

private theorem cube_const (n c : Nat) (v : Bits) : cubeSum n (fun _=>c) v=2^n*c := by
  induction n generalizing c with
  | zero=>simp [cubeSum]
  | succ n ih=>
    change cubeSum n (fun _=>c+c) v=_
    rw [ih,Nat.mul_add,Nat.pow_succ,Nat.mul_assoc,show 2*c=c+c by omega,Nat.mul_add]

private theorem slide (n l : Nat) (f : Bits→Nat) (v:Bits) :
    cubeSum (l+n) (fun z=>f (shift l z)) v=2^l*cubeSum n f (shift l v) := by
  induction n generalizing f with
  | zero=>
    have quiet (m : Nat) (le:m≤l) (v:Bits) :
        cubeSum m (fun z=>f (shift l z)) v=2^m*f (shift l v):=by
      induction m generalizing f with
      | zero=>simp [cubeSum]
      | succ m ih=>
        have same (z : Bits) : shift l (Rule30BooleanCube.flip z m)=shift l z:=by
          funext i;simp [shift,Rule30BooleanCube.flip,show l+i≠m by omega]
        have eq: pairSum m (fun z=>f (shift l z))=(fun z=>f (shift l z)+f (shift l z)):=by
          funext z;simp [pairSum,same]
        rw [cubeSum,eq,cube_add,ih f (by omega),Nat.pow_succ,Nat.mul_assoc,show 2*f (shift l v)=f (shift l v)+f (shift l v) by omega,Nat.mul_add]
    simpa only [Nat.add_zero,cubeSum] using quiet l (Nat.le_refl _) v
  | succ n ih=>
    have eq:pairSum (l+n) (fun z=>f (shift l z))=(fun z=>pairSum n f (shift l z)):=by
      funext z
      have trans:shift l (Rule30BooleanCube.flip z (l+n))=Rule30BooleanCube.flip (shift l z) n:=by
        funext i;by_cases e:i=n
        · subst i;simp [Rule30BooleanCube.flip,shift]
        · simp [Rule30BooleanCube.flip,shift,e]
      simp [pairSum,trans]
    rw [Nat.add_succ,cubeSum,cubeSum,eq,ih]

private theorem pad (n h : Nat) (f : Bits→Nat) (loc:depends n f) (v : Bits) :
    cubeSum (n+h) f v=2^h*cubeSum n f v := by
  induction h with
  | zero=>simp
  | succ h ih=>
    have eq:pairSum (n+h) f=(fun z=>f z+f z):=by
      funext z;unfold pairSum
      rw [loc (Rule30BooleanCube.flip z (n+h)) z (by intro i hi;simp [Rule30BooleanCube.flip,show i≠n+h by omega])]
    rw [Nat.add_succ,cubeSum,eq,cube_add,ih,Nat.pow_succ,Nat.mul_assoc,
      show 2*cubeSum n f v=cubeSum n f v+cubeSum n f v by omega,Nat.mul_add]

def localWeight (t i : Nat) (z:Bits) := bitWeight (A t i z)
def black (t : Nat) := cubeSum (t+1) (localWeight t t) blank

private theorem localWeight_depends (t i : Nat) : depends (i+1) (localWeight t i) := by
  intro a b e
  have h:=Rule30DiagonalReturn.locality i t (profile a) (profile b) (fun j le=>⟨rfl,e j (by omega)⟩)
  exact congrArg bitWeight ((h _ (Nat.le_refl _)).1)

theorem bulk (t l b : Nat) :
    cubeSum (l+t+1+b) (localWeight t (l+t)) blank=2^(l+b)*black t := by
  rw [pad (l+t+1) b _ (localWeight_depends _ _)]
  have shifted_:localWeight t (l+t)=(fun z=>localWeight t t (shift l z)):=by
    funext z;exact congrArg bitWeight (shifted _ _ z)
  rw [shifted_,show l+t+1=l+(t+1) by omega,slide]
  change 2^b*(2^l*black t)=_
  rw [Nat.pow_add,Nat.mul_left_comm,Nat.mul_assoc]

end Rule30BulkTruthTable
#print axioms Rule30BulkTruthTable.bulk
