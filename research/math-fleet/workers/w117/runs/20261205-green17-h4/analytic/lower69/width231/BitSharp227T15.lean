import BitSharp69

namespace Green17BitWitness.S227T15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def red : Nat := 0x601020040004c003424002000100280022401a080080840080800
def blue : Nat := 0x7fff9fefdffbfffb3ffcbdbffdfffeffd7ffddbfe5f7ff7f7bff7f7ff
def f := Nat.testBit red

theorem clean : cleared red 2 (227/2)=true := by decide +kernel
theorem blocked : cleared blue 16 (227/16)=true := by decide +kernel
theorem all_cells : cover red blue 227=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (0+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (0+2*j) == decide (j=15 ∨ j=32 ∨ j=37 ∨ j=54))=true := by decide +kernel

#print axioms clean
#print axioms blocked
#print axioms all_cells
#print axioms four
#print axioms shape
end Green17BitWitness.S227T15
