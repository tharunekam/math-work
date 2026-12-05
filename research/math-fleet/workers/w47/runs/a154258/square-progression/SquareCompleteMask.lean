module
prelude
public import SquarePrimeMask
public import FoldedCoverage
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

def exceptionalMask : Nat := 2^142 ||| (2^427 ||| (2^667 ||| (2^855 ||| 2^952)))
def Exceptional966 (r : Nat) : Prop :=
  r=142 ∨ r=427 ∨ r=667 ∨ r=855 ∨ r=952
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem completedMask : (squareCover primes 966 ||| exceptionalMask) &&& (2^966-1)=2^966-1 := by
  decide +kernel


end A154258.SquareProgression
#print axioms A154258.SquareProgression.completedMask
