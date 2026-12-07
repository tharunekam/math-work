prelude
import FleetHelpers.RootRestriction

namespace FleetHelpers.OrdinaryPairSharpness
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction

def edges : List Nat := [37,38,41,42,44,49,50,52,73,74,76,81,82,84,88,97,98,100,133,134,137,138,140,145,146,148,152,168,176,193,194,196,224,261,262,265,266,268,273,274,276,280,296,304,321,322,324,352,385,386,416,529,530,532,536,545,546,548,577,578,580,584,641,642,644,648,672,769,770,772,776,800]
def selected (t : Nat) : Bool := edges.contains t
def hasMissing (q : Nat) : Bool := (faces 10 q).any (fun t => !selected t)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

theorem seventyTwo : edgeCount 10 selected=72 := by decide +kernel

theorem tetraFree : Ordinary 10 selected := by
  have check : every hasMissing (masks 10 4)=true := by decide +kernel
  intro q hq
  have found : (faces 10 q).any (fun t => !selected t)=true := everyMem check hq
  obtain ⟨t,ht,off⟩ := List.any_eq_true.mp found
  exact ⟨t,ht,by simpa using off⟩

theorem missesPair : Uncovered 10 selected := by
  have check : every (fun t => !onPair t || !selected t) (masks 10 3)=true := by decide +kernel
  intro t ht marked
  simpa [marked] using everyMem check ht

theorem lowerWitness : ∃ p : Nat → Bool, Ordinary 10 p ∧ Uncovered 10 p ∧ edgeCount 10 p=72 :=
  ⟨selected,tetraFree,missesPair,seventyTwo⟩

#print axioms seventyTwo
#print axioms tetraFree
#print axioms missesPair
#print axioms lowerWitness
end FleetHelpers.OrdinaryPairSharpness
