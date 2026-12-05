import BitSharp69

namespace Green17BitWitness.S140T14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def red : Nat := 0x800040080008300400082001a000820
def blue : Nat := 0xffff7fffbff7fff7cffbfff7dffe5fff7df
def f := Nat.testBit red

theorem clean : cleared red 2 (140/2)=true := by decide +kernel
theorem blocked : cleared blue 16 (140/16)=true := by decide +kernel
theorem all_cells : cover red blue 140=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (0+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (0+2*j) == decide (j=14 ∨ j=31 ∨ j=36 ∨ j=53))=true := by decide +kernel

#print axioms clean
#print axioms blocked
#print axioms all_cells
#print axioms four
#print axioms shape
end Green17BitWitness.S140T14
