prelude
import FiniteRingCriterion

namespace Rule30FirstWrap
open Rule30PairSeparation (RuleLaw)
open Rule30RingCount (ringRow)

/-- An entirely finite cyclic test. Time zero is handled separately. -/
def clearRay (n:Nat) : Bool :=
  (List.range n).all (fun t=> !(ringRow (singleWord n) t (-1-(t:Int))))

def diagonal (n:Nat) : Bool :=
  if n=0 then false else ringRow (singleWord n) n 0

def corrected (n:Nat) : Bool :=
  if n=0 then true else if clearRay n then diagonal n else !diagonal n

theorem clearRay_iff (n:Nat) :
    clearRay n=true ↔ ∀t:Nat,t<n→ringRow (singleWord n) t (-1-(t:Int))=false := by
  simp [clearRay]

/-- The corrected finite diagonal equals every actual singleton bit without
any asymptotic assumption. -/
theorem corrected_eq (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (n:Nat) : corrected n=x n 0 := by
  by_cases zero:n=0
  · subst n;simp [corrected,seed]
  · have eqv: (x n 0=diagonal n) ↔ clearRay n=true := by
      rw [clearRay_iff,diagonal,if_neg zero]
      exact finite_ring_criterion x ux seed n (by omega)
    cases b:clearRay n with
    | true=>
      simpa only [corrected,if_neg zero,b,ite_true] using (eqv.mpr b).symm
    | false=>
      have no:x n 0≠diagonal n:=fun hit=>Bool.noConfusion ((eqv.mp hit).symm.trans b)
      simp only [corrected,if_neg zero,b,Bool.false_eq_true,ite_false]
      cases t:x n 0 <;> cases r:diagonal n <;> simp_all

def sign (b:Bool) : Int := if b then 1 else -1
def errorTerm (n:Nat) : Int :=
  if n=0 then 0 else if clearRay n then sign (diagonal n) else 0
def signedSum (f:Nat→Int) : Nat→Int
  | 0=>0
  | n+1=>signedSum f n+f n

theorem corrected_sign (n:Nat) :
    sign (corrected n)=2*errorTerm n-sign (diagonal n) := by
  by_cases z:n=0
  · subst n;decide
  · cases e:clearRay n <;> cases b:diagonal n <;>
      simp [corrected,errorTerm,z,e,b,sign]

theorem signed_prefix (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (N:Nat) :
    signedSum (fun t=>sign (x t 0)) N =
      2*signedSum errorTerm N-signedSum (fun t=>sign (diagonal t)) N := by
  induction N with
  | zero=>rfl
  | succ N ih=>
    rw [signedSum,signedSum,signedSum,ih,←corrected_eq x ux seed N,corrected_sign]
    omega

end Rule30FirstWrap
#print axioms Rule30FirstWrap.clearRay_iff
#print axioms Rule30FirstWrap.corrected_eq
#print axioms Rule30FirstWrap.corrected_sign
#print axioms Rule30FirstWrap.signed_prefix
