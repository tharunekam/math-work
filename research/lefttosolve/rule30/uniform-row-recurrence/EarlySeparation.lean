prelude
import FiniteWhiteFiber
import GapPopulation

namespace Rule30ArrivalSeparation
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (Fresh)
open Rule30WhiteProfile (pattern FrontState)

/-- An early arrival has a black eastern front within the stated distance
at the initial time. -/
def WithSlack (x : Nat→Int→Bool) (a h r : Nat) (z : Int) :=
  Fresh x a h z ∧ ∃ d:Nat,0<d ∧ d+r≤h ∧ x a (z+(d:Int))=true ∧
    ∀i:Nat,i<d→x a (z+(i:Int))=false

/-- All strictly interior bits of the western template beyond the old
eastern distance alternate. The bit at depth h violates that phase. -/
theorem marker (x : Nat→Int→Bool) (law : RuleLaw x) (a h r : Nat) (z : Int)
    (hr:0<r) (mark:WithSlack x a h r z) :
    (∀j:Nat,h-r<j→j<h→x a (z-(j:Int))=decide (j%2=1)) ∧
      x a (z-(h:Int))≠decide (h%2=1) := by
  obtain ⟨past,d,dp,dh,on,off⟩:=mark
  let shifted := fun t:Nat=>fun u:Int=>x t (z+u)
  have ll:RuleLaw shifted := by
    intro t i
    dsimp [shifted]
    rw [law,show z+i-1=z+(i-1) by omega,show z+i+1=z+(i+1) by omega]
  have bound:FrontState (fun i:Nat=>shifted a (i:Int)) d := ⟨off,on⟩
  have form:=(Rule30WhiteFiber.first_black_iff shifted ll a d h dp bound).mp (by
    change (∀k:Nat,k<h→x (a+k) (z+0)=false) ∧ x (a+h) (z+0)=true
    rw [Int.add_zero]
    exact ⟨past.1,past.2⟩)
  have alt (j:Nat) (high:d<j) : pattern d (j+1)=decide (j%2=1) := by
    by_cases q:j%2=1 <;> simp [pattern,high,q,show j≠d by omega]
  constructor
  · intro j high low
    have val:=form.1 j low
    change x a (z+ -(j:Int))=pattern d (j+1) at val
    rwa [alt j (by omega)] at val
  · have val:=form.2
    change x a (z+ -(h:Int))≠pattern d (h+1) at val
    rwa [alt h (by omega)] at val

/-- Every two early first arrivals are separated by nearly their full
common slack. Even separation violates the final template bit; odd
separation violates the common alternating part of the two templates. -/
theorem spaced (x : Nat→Int→Bool) (law : RuleLaw x) (a h r k : Nat) (z : Int)
    (positive:0<k) (a0:WithSlack x a h r z) (a1:WithSlack x a h r (z+(k:Int))) :
    r≤k+1 := by
  by_cases ok:r≤k+1
  · exact ok
  exfalso
  have small:r≤h := by obtain ⟨_,_,_,e,_⟩:=a0;omega
  have L:=marker x law a h r z (by omega) a0
  have R:=marker x law a h r (z+(k:Int)) (by omega) a1
  by_cases even:k%2=0
  · have val:=L.1 (h-k) (by omega) (by omega)
    apply R.2
    rw [show z+(k:Int)-(h:Int)=z-((h-k:Nat):Int) by omega,val]
    by_cases ph:h%2=1
    · simp [ph,show (h-k)%2=1 by omega]
    · simp [ph,show (h-k)%2≠1 by omega]
  · have l:=L.1 (h-1-k) (by omega) (by omega)
    have rr:=R.1 (h-1) (by omega) (by omega)
    rw [show z+(k:Int)-((h-1:Nat):Int)=z-((h-1-k:Nat):Int) by omega,l] at rr
    by_cases parity:(h-1)%2=1
    · simp [parity,show (h-1-k)%2≠1 by omega] at rr
    · simp [parity,show (h-1-k)%2=1 by omega] at rr

end Rule30ArrivalSeparation
#print axioms Rule30ArrivalSeparation.marker
#print axioms Rule30ArrivalSeparation.spaced
