import BitSharp69

namespace Green17BitWitness.S229T16
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def red : Nat := 0x1804080100013000d0d0008000400a000890068200202100202000
def blue : Nat := 0x1fffe7fbf7fefffecfff2f2fff7fffbff5fff76ff97dffdfdeffdfdfff
def f := Nat.testBit red

theorem clean : cleared red 2 (229/2)=true := by decide +kernel
theorem blocked : cleared blue 16 (229/16)=true := by decide +kernel
theorem all_cells : cover red blue 229=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (0+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (0+2*j) == decide (j=16 ∨ j=33 ∨ j=38 ∨ j=55))=true := by decide +kernel

#print axioms clean
#print axioms blocked
#print axioms all_cells
#print axioms four
#print axioms shape
end Green17BitWitness.S229T16
