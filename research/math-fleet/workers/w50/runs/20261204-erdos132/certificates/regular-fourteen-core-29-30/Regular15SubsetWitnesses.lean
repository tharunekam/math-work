import Regular15SharpCounts

namespace Erdos132.RegularFifteenCoreCounts

open Quartic

/-- Every entry is the actual chord of a pair of selected direction indices. -/
def pairLabels (sites : List Nat) : List Quartic :=
  sites.flatMap fun i => ((sites.filter fun j => decide (j<i)).map fun j =>
    let d := i-j
    (old[min d (15-d)-1]?).getD (constant 0))

def shapeMasks (k : Nat) : List Nat := if k=4 then minimalFour else minimalSix

def shapeCert (k : Nat) (sites : List Nat) : Bool :=
  (shapeMasks k).any fun mask => (oldOffsets mask).all fun w => (pairLabels sites).contains w

def standardTail (first : Nat) : List Nat := (List.range 15).filter fun j => decide (first<j)

def shapesAt (a k : Nat) : Bool :=
  (combinations (standardTail a) (k-1)).all fun tail => shapeCert k (a::tail)

def shapePair (a : Nat) : Bool := shapesAt a 4 && shapesAt a 6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem shape_0 : shapePair 0=true := by decide +kernel
theorem shape_1 : shapePair 1=true := by decide +kernel
theorem shape_2 : shapePair 2=true := by decide +kernel
theorem shape_3 : shapePair 3=true := by decide +kernel
theorem shape_4 : shapePair 4=true := by decide +kernel
theorem shape_5 : shapePair 5=true := by decide +kernel
theorem shape_6 : shapePair 6=true := by decide +kernel
theorem shape_7 : shapePair 7=true := by decide +kernel
theorem shape_8 : shapePair 8=true := by decide +kernel
theorem shape_9 : shapePair 9=true := by decide +kernel
theorem shape_10 : shapePair 10=true := by decide +kernel
theorem shape_11 : shapePair 11=true := by decide +kernel
theorem shape_12 : shapePair 12=true := by decide +kernel
theorem shape_13 : shapePair 13=true := by decide +kernel
theorem shape_14 : shapePair 14=true := by decide +kernel

#print axioms shape_0
#print axioms shape_1
#print axioms shape_2
#print axioms shape_3
#print axioms shape_4
#print axioms shape_5
#print axioms shape_6
#print axioms shape_7
#print axioms shape_8
#print axioms shape_9
#print axioms shape_10
#print axioms shape_11
#print axioms shape_12
#print axioms shape_13
#print axioms shape_14
end Erdos132.RegularFifteenCoreCounts
