module
prelude
public import GlobalParetoFrontier

@[expose] public section
namespace Erdos41.GlobalParetoFive
open GlobalParetoFrontier SuffixPareto

set_option maxRecDepth 131072
set_option maxHeartbeats 500000000

def rank2Faces : List (List Nat) := [
  [1]]

theorem rank2_iff (d : List Nat) (len : d.length=1) :
    Feasible d ↔ ∃ f∈rank2Faces,Below f d :=
  exact_iff 1 rank2Faces (by decide +kernel) (by decide +kernel) d len

def rank3Faces : List (List Nat) := [
  [1,4]]

theorem rank3_iff (d : List Nat) (len : d.length=2) :
    Feasible d ↔ ∃ f∈rank3Faces,Below f d :=
  exact_iff 2 rank3Faces (by decide +kernel) (by decide +kernel) d len

def rank4Faces : List (List Nat) := [
  [1,7,11],
  [1,5,12],
  [1,4,13]]

theorem rank4_iff (d : List Nat) (len : d.length=3) :
    Feasible d ↔ ∃ f∈rank4Faces,Below f d :=
  exact_iff 3 rank4Faces (by decide +kernel) (by decide +kernel) d len

def rank5Faces : List (List Nat) := [
  [1,15,18,23],
  [3,8,22,23],
  [1,4,15,24],
  [2,5,14,27],
  [3,4,13,28],
  [1,7,11,30],
  [1,6,14,31],
  [1,4,13,32],
  [1,5,12,32]]

theorem rank5_iff (d : List Nat) (len : d.length=4) :
    Feasible d ↔ ∃ f∈rank5Faces,Below f d :=
  exact_iff 4 rank5Faces (by decide +kernel) (by decide +kernel) d len

end Erdos41.GlobalParetoFive
#print axioms Erdos41.GlobalParetoFive.rank2_iff
#print axioms Erdos41.GlobalParetoFive.rank3_iff
#print axioms Erdos41.GlobalParetoFive.rank4_iff
#print axioms Erdos41.GlobalParetoFive.rank5_iff
