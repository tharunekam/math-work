module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows20 : List Entry := [
  ⟨11699,2,[2,5849]⟩,
  ⟨11719,6,[2,3,3,3,7,31]⟩,
  ⟨11783,5,[2,43,137]⟩,
  ⟨11969,3,[2,2,2,2,2,2,11,17]⟩,
  ⟨12119,7,[2,73,83]⟩,
  ⟨12211,2,[2,3,5,11,37]⟩,
  ⟨12289,11,[2,2,2,2,2,2,2,2,2,2,2,2,3]⟩,
  ⟨12409,7,[2,2,2,3,11,47]⟩,
  ⟨12433,13,[2,2,2,2,3,7,37]⟩,
  ⟨12539,2,[2,6269]⟩,
  ⟨12553,5,[2,2,2,3,523]⟩,
  ⟨12919,6,[2,3,2153]⟩,
  ⟨13183,3,[2,3,13,13,13]⟩,
  ⟨13339,2,[2,3,3,3,13,19]⟩,
  ⟨13537,7,[2,2,2,2,2,3,3,47]⟩,
  ⟨13841,6,[2,2,2,2,5,173]⟩]

theorem good20 : rows20.all checks = true := by decide +kernel

#print axioms good20
end MathFleet.W406.LucasScalars
