import Sharp69Base

namespace Green17Sharp69.S229T16
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def f (i : Nat) : Bool := (0x1804080100013000d0d0008000400a000890068200202100202000 : Nat).testBit i

theorem red : redOK f 229=true := by decide +kernel
theorem blue : blueOK f 229=true := by decide +kernel
theorem four : Green17Prefix204.count (fun j => f (0+2*j)) 0 69=4 := by decide +kernel
theorem shape : (List.range 69).all (fun j => f (0+2*j) == decide (j=16 ∨ j=33 ∨ j=38 ∨ j=55))=true := by decide +kernel

#print axioms red
#print axioms blue
#print axioms four
#print axioms shape
end Green17Sharp69.S229T16
