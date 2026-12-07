prelude
import NineteenRows

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (fCount bCount threshold)

/-- The genuine single-black-seed orbit satisfies the same rowwise estimate
for the preceding h ticks at every age a+h, with no dependence on a. -/
theorem singleton_nineteen (x : Nat→Int→Bool) (law : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (a h s : Nat)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h (-((a+h:Nat):Int)) (2*(a+h)+1)≤
      19*bCount x (a+h) (-((a+h:Nat):Int)) (2*(a+h)+1) := by
  have on : x 0 0=true := by simp [seed]
  have zero (w : Int) (ne : w≠0) : x 0 w=false := by simp [seed,ne]
  have lw:=Rule30FirstArrival.right_corner x law 0 a (-(a:Int))
    (by rw [show -(a:Int)+(a:Int)=0 by omega];exact on) (fun w lo hi=>zero w (by omega))
  have rw_:=Rule30FirstArrival.left_corner x law 0 a (a:Int)
    (by simpa using on) (fun w lo hi=>zero w (by omega))
  rw [Nat.zero_add] at lw rw_
  have outside (z : Int) (out : z< -(a:Int) ∨ (a:Int)<z) : x a z=false := by
    have bound:=Rule30FirstArrival.empty_cone x law 0 a z (fun w lo hi=>zero w (by omega))
    simpa using bound
  have r:=finite_nineteen x law a h s (2*a) (-(a:Int)) large old lw
    (by rwa [show -(a:Int)+((2*a:Nat):Int)=(a:Int) by omega])
    (fun z lo=>outside z (Or.inl lo)) (fun z hi=>outside z (Or.inr (by omega)))
  simpa only [show -(a:Int)-(h:Int)= -((a+h:Nat):Int) by omega,
    show h+2*a+h+1=2*(a+h)+1 by omega] using r

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.singleton_nineteen
