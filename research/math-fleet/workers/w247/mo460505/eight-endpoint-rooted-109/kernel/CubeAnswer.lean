prelude
import Case0
import Case1
import Case2
import Case3
import Case4
import Case5
import Case6
import Case7
import Case8
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
noncomputable section
namespace W247.Cube
def cubePlane : Bool → Bool → Bool → List Nat
  | false, false, false => sec0
  | false, false, true => sec1
  | false, true, false => sec2
  | false, true, true => sec3
  | true, false, false => sec4
  | true, false, true => sec5
  | true, true, false => sec6
  | true, true, true => sec7
def endpoint (direction : Nat) (bit : Bool) := 2*direction-1+(if bit then 1 else 0)

theorem eightEndpointHulls (a b c : Bool) {P : Nat → Prop} (closed : Closed P)
    (hA : P (endpoint 1 a)) (hB : P (endpoint 2 b)) (hC : P (endpoint 3 c)) :
    ∀ x ∈ cubePlane a b c, P x := by
  cases a <;> cases b <;> cases c
  · exact generate0 closed hA hB hC
  · exact generate1 closed hA hB hC
  · exact generate2 closed hA hB hC
  · exact generate3 closed hA hB hC
  · exact generate4 closed hA hB hC
  · exact generate5 closed hA hB hC
  · exact generate6 closed hA hB hC
  · exact generate7 closed hA hB hC
theorem cubePlaneSize (a b c : Bool) : (cubePlane a b c).length = 13 ∧ (cubePlane a b c).Nodup := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def eightPlanes := [sec0,sec1,sec2,sec3,sec4,sec5,sec6,sec7]
theorem eightPlanesDistinct : eightPlanes.length = 8 ∧ eightPlanes.Nodup := by decide +kernel

theorem noThirteenPointPlaneThroughTheThreeRootLines {P : Nat → Prop}
    (closed : Closed P) (root : P 0) (first : P 1) (second : P 3) (third : P 5) :
    ∃ witnesses : List Nat, witnesses.length = 14 ∧ witnesses.Nodup ∧ ∀ x ∈ witnesses, P x := by
  refine ⟨5 :: rootAB, by decide +kernel, by decide +kernel, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with e | h
  · exact e ▸ third
  · exact generateRootAB closed root first second x h

#print axioms eightEndpointHulls
#print axioms cubePlaneSize
#print axioms eightPlanesDistinct
#print axioms noThirteenPointPlaneThroughTheThreeRootLines

end W247.Cube
