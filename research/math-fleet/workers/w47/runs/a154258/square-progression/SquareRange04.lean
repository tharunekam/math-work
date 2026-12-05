module
prelude
public import SquarePrimeMask
public import FoldedCoverage
@[expose] public section
namespace A154258.SquareProgression
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem covers04 : ∀ i : Fin 32, coverCheck primes (i.val+129) = true := by decide +kernel
end A154258.SquareProgression
#print axioms A154258.SquareProgression.covers04
