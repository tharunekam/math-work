import Sharp69Base

namespace Green17Sharp69.S138T13
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def f (i : Nat) : Bool := (0x8a000100200022401082020004008000 : Nat).testBit i

theorem red : redOK f 138=true := by decide +kernel
theorem blue : blueOK f 138=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (0+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (0+2*j) == decide (j=13 ∨ j=30 ∨ j=35 ∨ j=52))=true := by decide +kernel

#print axioms red
#print axioms blue
#print axioms four
#print axioms shape
end Green17Sharp69.S138T13
