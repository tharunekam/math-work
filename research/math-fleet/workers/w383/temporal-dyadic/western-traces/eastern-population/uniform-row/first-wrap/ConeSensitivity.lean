prelude
import PeriodicPatch

namespace Rule30FirstWrap
open Rule30PairSeparation (RuleLaw light_cone)

private theorem cone (x y:Nat→Int→Bool) (ux:RuleLaw x) (uy:RuleLaw y)
    (k:Nat) (z:Int) (same:∀v:Int,z-(k:Int)≤v→v≤z+(k:Int)→x 0 v=y 0 v) :
    x k z=y k z := by
  simpa only [Nat.zero_add] using light_cone x y ux uy 0 (z-(k:Int)) (z+(k:Int)) same k z (by omega) (by omega)

private theorem left_xor (a b c d:Bool) (diff:a≠b) :
    a ^^ (c || d) ≠ b ^^ (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +revert

private theorem right_xor (a b c d:Bool) :
    (a ^^ (b || c) ≠ a ^^ (b || d)) ↔ b=false ∧ c≠d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Flipping only the far western endpoint of a backward cone always flips
its apex. -/
theorem west_endpoint (x y:Nat→Int→Bool) (ux:RuleLaw x) (uy:RuleLaw y)
    (k:Nat) (z:Int) (edge:x 0 (z-(k:Int))≠y 0 (z-(k:Int)))
    (same:∀v:Int,z-(k:Int)<v→v≤z+(k:Int)→x 0 v=y 0 v) :
    x k z≠y k z := by
  induction k generalizing z with
  | zero=>simpa using edge
  | succ k ih=>
    have left:=ih (z-1) (by simpa only [show z-1-(k:Int)=z-((k+1:Nat):Int) by omega] using edge)
      (fun v lo hi=>same v (by omega) (by omega))
    have mid:=cone x y ux uy k z (fun v lo hi=>same v (by omega) (by omega))
    have right:=cone x y ux uy k (z+1) (fun v lo hi=>same v (by omega) (by omega))
    rw [ux k z,uy k z,mid,right]
    exact left_xor _ _ _ _ left

/-- A flip at the eastern endpoint reaches the apex exactly when every
center along its inward diagonal is white. -/
theorem east_endpoint (x y:Nat→Int→Bool) (ux:RuleLaw x) (uy:RuleLaw y)
    (k:Nat) (z:Int) (edge:x 0 (z+(k:Int))≠y 0 (z+(k:Int)))
    (same:∀v:Int,z-(k:Int)≤v→v<z+(k:Int)→x 0 v=y 0 v) :
    (x k z≠y k z) ↔ ∀i:Nat,i<k→x i (z+(k:Int)-1-(i:Int))=false := by
  induction k generalizing z with
  | zero=>constructor
           · intro _ _ bad;omega
           · intro _;simpa using edge
  | succ k ih=>
    have right:=ih (z+1) (by simpa only [show z+1+(k:Int)=z+((k+1:Nat):Int) by omega] using edge)
      (fun v lo hi=>same v (by omega) (by omega))
    have left:=cone x y ux uy k (z-1) (fun v lo hi=>same v (by omega) (by omega))
    have mid:=cone x y ux uy k z (fun v lo hi=>same v (by omega) (by omega))
    rw [ux k z,uy k z,←left,←mid,right_xor,right]
    constructor
    · rintro ⟨last,prev⟩ i hi
      by_cases lt:i<k
      · simpa only [show z+((k+1:Nat):Int)-1-(i:Int)=z+1+(k:Int)-1-(i:Int) by omega] using prev i lt
      · rw [show z+((k+1:Nat):Int)-1-(i:Int)=z by omega,show i=k by omega]
        exact last
    · intro all_
      refine ⟨?_,?_⟩
      · simpa only [show z+((k+1:Nat):Int)-1-(k:Int)=z by omega] using all_ k (by omega)
      · intro i hi
        simpa only [show z+((k+1:Nat):Int)-1-(i:Int)=z+1+(k:Int)-1-(i:Int) by omega] using all_ i (by omega)

end Rule30FirstWrap
#print axioms Rule30FirstWrap.west_endpoint
#print axioms Rule30FirstWrap.east_endpoint
