module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows2 : List Entry := [
  ⟨139,2,[2,3,23]⟩,
  ⟨149,2,[2,2,37]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨163,2,[2,3,3,3,3]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨181,2,[2,2,3,3,5]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨193,5,[2,2,2,2,2,2,3]⟩,
  ⟨197,2,[2,2,7,7]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨211,2,[2,3,5,7]⟩,
  ⟨223,3,[2,3,37]⟩,
  ⟨227,2,[2,113]⟩]

theorem good2 : rows2.all checks = true := by decide +kernel

#print axioms good2
end MathFleet.W406.LucasScalars
