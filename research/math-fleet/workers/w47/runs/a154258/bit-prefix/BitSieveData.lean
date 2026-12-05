module

prelude
public import ShiftBits
public import PeriodicMask

@[expose] public section

namespace A154258.Bits

/-- For this divisor, only its own position may belong to both the prime and divisor masks. -/
def factorTest (P B q : Nat) : Bool :=
  if q < 2 then true else
    let k := B.log2 + 1 - q.log2
    decide (B < q * 2^k ∧ ((P &&& PrimeMask.mask q k) ||| 2^q) = 2^q)

end A154258.Bits
