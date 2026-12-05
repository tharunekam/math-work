import Sharp69Base

namespace Green17Sharp69.S140T14
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def f (i : Nat) : Bool := (0x800040080008300400082001a000820 : Nat).testBit i

theorem red : redOK f 140=true := by decide +kernel
theorem blue : blueOK f 140=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (0+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (0+2*j) == decide (j=14 ∨ j=31 ∨ j=36 ∨ j=53))=true := by decide +kernel

#print axioms red
#print axioms blue
#print axioms four
#print axioms shape
end Green17Sharp69.S140T14
