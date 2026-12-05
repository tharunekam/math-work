import W51DenseGate

namespace W51.DenseGate

/-- Number of recorded exceptional ticks among the next n steps from A. -/
def exceptions (bad : Nat → Bool) (A : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => exceptions bad A n + if bad (A+n) then 1 else 0

def prediction (mode : Bool) (i : Nat) : Bool :=
  (if mode then 0x607f else 0x3f7f : Nat).testBit i

def cost (i x : Nat) (m k : Bool) : Nat :=
  if m≠k ∨ gate i x≠prediction m i then 1 else 0

#print axioms exceptions
#print axioms prediction
#print axioms cost
end W51.DenseGate
