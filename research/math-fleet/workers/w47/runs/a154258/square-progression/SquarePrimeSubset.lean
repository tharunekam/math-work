module
prelude
public import SquarePrimeMask
public import BitData65535
import Init.ByCases
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem contained : primes &&& (Bits.Cert65535.P ||| 2^2) = primes := by decide +kernel


end A154258.SquareProgression
#print axioms A154258.SquareProgression.contained
