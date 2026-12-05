import BitSharp69

namespace Green17BitWitness.S138T13
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def red : Nat := 0x8a000100200022401082020004008000
def blue : Nat := 0x3ff75fffeffdfffddbfef7dfdfffbff7fff
def f := Nat.testBit red

theorem clean : cleared red 2 (138/2)=true := by decide +kernel
theorem blocked : cleared blue 16 (138/16)=true := by decide +kernel
theorem all_cells : cover red blue 138=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (0+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (0+2*j) == decide (j=13 ∨ j=30 ∨ j=35 ∨ j=52))=true := by decide +kernel

#print axioms clean
#print axioms blocked
#print axioms all_cells
#print axioms four
#print axioms shape
end Green17BitWitness.S138T13
