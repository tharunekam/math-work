prelude
import RightFrontCriterion
import RingSignedPrefix

namespace Rule30FirstWrap
open Rule30PairSeparation (RuleLaw)
open Rule30RingCount (ringRow)

def evenParity (x:Nat→Int→Bool) (m:Nat) : Nat→Bool
  | 0=>false
  | k+1=>evenParity x m k ^^ front x ((2*(k+1):Nat):Int) (m+k)

private theorem xor_rotate (a b c:Bool) : a ^^ (b ^^ c)=b ^^ (c ^^ a) := by
  cases a <;> cases b <;> cases c <;> decide

/-- The bit adjacent to a white odd-column ray is the running XOR of
the even-column values alongside it. -/
theorem beside_white (x:Nat→Int→Bool) (ux:RuleLaw x) (m k:Nat)
    (white:∀i:Nat,i<k→front x ((2*i+1:Nat):Int) (m+i)=false) :
    front x ((2*k:Nat):Int) (m+k)=front x 0 m ^^ evenParity x m k := by
  induction k with
  | zero=>simp [evenParity]
  | succ k ih=>
    rw [show m+(k+1)=(m+k)+1 by omega,front_tick x ux,
      show ((2*(k+1):Nat):Int)-1=((2*k+1:Nat):Int) by omega,
      show ((2*(k+1):Nat):Int)-2=((2*k:Nat):Int) by omega,
      white k (by omega),Bool.false_or,ih (fun i hi=>white i (by omega)),evenParity]
    exact xor_rotate _ _ _

def stageGate (x:Nat→Int→Bool) (m k:Nat) : Bool :=
  (List.range k).all (fun i=> !(front x ((2*i+1:Nat):Int) (m+i)))

theorem stageGate_iff (x:Nat→Int→Bool) (m k:Nat) :
    stageGate x m k=true ↔ ∀i:Nat,i<k→front x ((2*i+1:Nat):Int) (m+i)=false := by
  simp [stageGate]

def signedStage (x:Nat→Int→Bool) (m k:Nat) : Int :=
  if stageGate x m k then sign (front x ((2*k:Nat):Int) (m+k)) else 0

/-- At the actual diagonal, the finite-stage statistic is exactly the
signed exceptional term in the registered finite-ring reduction. -/
theorem diagonal_stage (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (m:Nat) (pos:0<m) :
    errorTerm (2*m)=signedStage x m m := by
  have nz:2*m≠0:=by omega
  have endbit:front x ((2*m:Nat):Int) (m+m)=x (2*m) 0:=by
    unfold front
    rw [show m+m=2*m by omega,Int.sub_self]
  have gate:(clearRay (2*m)=true) ↔ stageGate x m m=true := by
    rw [clearRay_iff,stageGate_iff,←finite_ring_criterion x ux seed _ (by omega),
      even_character x ux seed m pos]
  by_cases equality:x (2*m) 0=ringRow (singleWord (2*m)) (2*m) 0
  · have yes:clearRay (2*m)=true:=(clearRay_iff _).mpr ((finite_ring_criterion x ux seed _ (by omega)).mp equality)
    rw [errorTerm,if_neg nz,yes,signedStage,gate.mp yes,endbit,equality,diagonal,if_neg nz] <;> rfl
  · have no:clearRay (2*m)≠true:=fun h=>equality ((finite_ring_criterion x ux seed _ (by omega)).mpr ((clearRay_iff _).mp h))
    have no':stageGate x m m≠true:=fun h=>no (gate.mpr h)
    simp [errorTerm,signedStage,nz,no,no']

/-- At an even record the signed stage cancels exactly between the two
lifts of each phase of the old period. -/
theorem opposite_stage (x:Nat→Int→Bool) (k p:Nat)
    (repeat:∀m,stageGate x (m+p) k=stageGate x m k)
    (flip:∀t,front x ((2*k:Nat):Int) (t+p)= !front x ((2*k:Nat):Int) t) (m:Nat) :
    signedStage x (m+p) k= -signedStage x m k := by
  unfold signedStage
  rw [repeat,show m+p+k=(m+k)+p by omega,flip]
  cases stageGate x m k <;> cases front x ((2*k:Nat):Int) (m+k) <;> decide

end Rule30FirstWrap
#print axioms Rule30FirstWrap.beside_white
#print axioms Rule30FirstWrap.stageGate_iff
#print axioms Rule30FirstWrap.diagonal_stage
#print axioms Rule30FirstWrap.opposite_stage
