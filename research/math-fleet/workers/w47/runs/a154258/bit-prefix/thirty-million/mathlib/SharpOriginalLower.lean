module

public import ExactRepresentation
public import SharpLower


public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits

/-- Every prime representation of the extremal input has this lower bound on its Fibonacci contribution. -/
theorem least_original_shift {p s t : Nat} (prime : p.Prime) (hs : 1<s) (ht : 1<t)
    (eq : p + Nat.fib s + Nat.fib t^2 = 17582216) :
    196443 ≤ Nat.fib s + Nat.fib t^2 := by
  have coreEq : p + (Core.fibPair s).1 + (Core.fibPair t).1^2 = 17582216 := by
    simpa only [Core.fibPair_eq] using eq
  simpa only [Core.fibPair_eq] using Sharp.least_shift_at_17582216 p s t
    ((Core.prime_iff_unit_factors p).mp prime).2 hs ht coreEq

#print axioms least_original_shift
end A154258.SegmentedPrimeCover
