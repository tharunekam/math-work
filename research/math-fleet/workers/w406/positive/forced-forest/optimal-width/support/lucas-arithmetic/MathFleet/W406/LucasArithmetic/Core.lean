module
public import Init
@[expose] public section

/- Arithmetic premises of the Lucas certificates for 395 prime entries used in the
finite prime-43 certificate. Modular exponentiation is the base-256 definition
from W406 PrimeCertificates, adapted from W114's zero-three checker. -/
namespace MathFleet.W406.LucasScalars

def modPow (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % n
  | f+1, a, e =>
    if e=0 then 1 % n
    else ((modPow n f a (e/256))^256 * a^(e%256)) % n

structure Entry where
  n : Nat
  witness : Nat
  factors : List Nat

def checks (r : Entry) : Bool :=
  let n := r.n
  decide (r.factors.prod = n-1) &&
    decide (n-1 < 256^16) &&
    decide (modPow n 16 r.witness (n-1) = 1%n) &&
    r.factors.all (fun p => decide (modPow n 16 r.witness ((n-1)/p) ≠ 1%n))

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

end MathFleet.W406.LucasScalars
