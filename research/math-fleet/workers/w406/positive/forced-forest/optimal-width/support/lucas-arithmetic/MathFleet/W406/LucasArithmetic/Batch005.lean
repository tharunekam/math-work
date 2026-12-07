module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows5 : List Entry := [
  ⟨431,7,[2,5,43]⟩,
  ⟨433,5,[2,2,2,2,3,3,3]⟩,
  ⟨439,15,[2,3,73]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨457,13,[2,2,2,3,19]⟩,
  ⟨461,2,[2,2,5,23]⟩,
  ⟨463,3,[2,3,7,11]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨487,3,[2,3,3,3,3,3]⟩,
  ⟨499,7,[2,3,83]⟩,
  ⟨503,5,[2,251]⟩,
  ⟨509,2,[2,2,127]⟩,
  ⟨521,3,[2,2,2,5,13]⟩,
  ⟨523,2,[2,3,3,29]⟩,
  ⟨541,2,[2,2,3,3,3,5]⟩,
  ⟨547,2,[2,3,7,13]⟩]

theorem good5 : rows5.all checks = true := by decide +kernel

#print axioms good5
end MathFleet.W406.LucasScalars
