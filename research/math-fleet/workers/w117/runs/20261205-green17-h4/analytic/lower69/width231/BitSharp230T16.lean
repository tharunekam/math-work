import BitSharp69

namespace Green17BitWitness.S230T16
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def red : Nat := 0x3008100200026001a1a001000080140011200d0400404200404000
def blue : Nat := 0x3fffcff7effdfffd9ffe5e5ffeffff7febffeedff2fbffbfbdffbfbfff
def f := Nat.testBit red

theorem clean : cleared red 2 (230/2)=true := by decide +kernel
theorem blocked : cleared blue 16 (230/16)=true := by decide +kernel
theorem all_cells : cover red blue 230=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (1+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (1+2*j) == decide (j=16 ∨ j=33 ∨ j=38 ∨ j=55))=true := by decide +kernel

#print axioms clean
#print axioms blocked
#print axioms all_cells
#print axioms four
#print axioms shape
end Green17BitWitness.S230T16
