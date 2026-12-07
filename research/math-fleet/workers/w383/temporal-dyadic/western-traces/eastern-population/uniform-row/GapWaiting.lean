prelude
import FiniteWhiteFiber
import GapPopulation

namespace Rule30GapWaiting
open Rule30PairSeparation (RuleLaw)
open Rule30WhiteProfile (FrontState pattern)
open Rule30GapBudget (Fresh)

/-- For the midpoint of a bounded white gap, the extra waiting time
beyond first contact is exactly the length of one alternating word read
west of the old left endpoint. All cells farther east are immaterial. -/
theorem midpoint (x : Nat→Int→Bool) (law : RuleLaw x) (a d k : Nat) (z : Int)
    (dp:0<d) (left:x a (z-(d:Int))=true) (right:x a (z+(d:Int))=true)
    (blank:∀u:Int,z-(d:Int)<u→u<z+(d:Int)→x a u=false) :
    Fresh x a (d+1+k) z ↔
      ((∀j:Nat,j<k→x a (z-(d:Int)-1-(j:Int))=decide ((d+1+j)%2=1)) ∧
       x a (z-(d:Int)-1-(k:Int))≠decide ((d+1+k)%2=1)) := by
  let row:=fun t:Nat=>fun u:Int=>x t (z+u)
  have rr:RuleLaw row := by
    intro t i
    dsimp [row]
    rw [law,show z+i-1=z+(i-1) by omega,show z+i+1=z+(i+1) by omega]
  have front:FrontState (fun i:Nat=>row a (i:Int)) d :=
    ⟨fun i hi=>blank _ (by omega) (by omega),right⟩
  have result:=Rule30WhiteFiber.first_black_iff row rr a d (d+1+k) dp front
  have shift (n:Nat):row a (-(n:Int))=x a (z-(n:Int)) := rfl
  have outside (j:Nat):row a (-((d+1+j:Nat):Int))=x a (z-(d:Int)-1-(j:Int)) := by
    rw [shift,show z-((d+1+j:Nat):Int)=z-(d:Int)-1-(j:Int) by omega]
  have parity (j:Nat):pattern d (d+1+j+1)=decide ((d+1+j)%2=1) := by
    by_cases e:(d+1+j)%2=1 <;> simp [pattern,e,show d<d+1+j by omega,show d+1+j≠d by omega]
  have basic (i:Nat) (le:i≤d): row a (-(i:Int))=pattern d (i+1) := by
    rw [shift]
    by_cases eq:i=d
    · subst i;simp [pattern,left]
    · rw [blank _ (by omega) (by omega)]
      simp [pattern,eq,show ¬d<i by omega]
  constructor
  · intro fresh
    have t:=result.mp (by
      change (∀i:Nat,i<d+1+k→x (a+i) (z+0)=false) ∧ x (a+(d+1+k)) (z+0)=true
      rw [Int.add_zero];exact ⟨fresh.1,fresh.2⟩)
    constructor
    · intro j hj
      have b:=t.1 (d+1+j) (by omega)
      rwa [outside,parity] at b
    · have b:=t.2
      rwa [outside,parity] at b
  · intro ⟨agree,wrong⟩
    have res:=result.mpr (by
      constructor
      · intro i hi
        by_cases before:i≤d
        · exact basic i before
        · let j:=i-(d+1)
          have eq:d+1+j=i := by dsimp [j];omega
          rw [←eq,outside,parity]
          exact agree j (by dsimp [j];omega)
      · rwa [outside,parity])
    change (∀i:Nat,i<d+1+k→x (a+i) (z+0)=false) ∧ x (a+(d+1+k)) (z+0)=true at res
    rw [Int.add_zero] at res
    exact ⟨res.1,res.2⟩

end Rule30GapWaiting
#print axioms Rule30GapWaiting.midpoint
