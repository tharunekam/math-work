module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows12 : List Entry := [
  ⟨1951,3,[2,3,5,5,13]⟩,
  ⟨1997,2,[2,2,499]⟩,
  ⟨2003,5,[2,7,11,13]⟩,
  ⟨2027,2,[2,1013]⟩,
  ⟨2143,3,[2,3,3,7,17]⟩,
  ⟨2153,3,[2,2,2,269]⟩,
  ⟨2161,23,[2,2,2,2,3,3,3,5]⟩,
  ⟨2251,7,[2,3,3,5,5,5]⟩,
  ⟨2267,2,[2,11,103]⟩,
  ⟨2339,2,[2,7,167]⟩,
  ⟨2347,3,[2,3,17,23]⟩,
  ⟨2351,13,[2,5,5,47]⟩,
  ⟨2357,2,[2,2,19,31]⟩,
  ⟨2377,5,[2,2,2,3,3,3,11]⟩,
  ⟨2423,5,[2,7,173]⟩,
  ⟨2437,2,[2,2,3,7,29]⟩]

theorem good12 : rows12.all checks = true := by decide +kernel

#print axioms good12
end MathFleet.W406.LucasScalars
