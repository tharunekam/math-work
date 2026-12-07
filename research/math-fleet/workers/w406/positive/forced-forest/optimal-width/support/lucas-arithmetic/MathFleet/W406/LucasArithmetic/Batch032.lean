module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows32 : List Entry := [
  ⟨289249,34,[2,2,2,2,2,3,23,131]⟩,
  ⟨292631,11,[2,5,13,2251]⟩,
  ⟨294751,3,[2,3,3,5,5,5,131]⟩,
  ⟨296129,3,[2,2,2,2,2,2,7,661]⟩,
  ⟨303361,23,[2,2,2,2,2,2,2,2,3,5,79]⟩,
  ⟨304457,3,[2,2,2,19,2003]⟩,
  ⟨324101,2,[2,2,5,5,7,463]⟩,
  ⟨329471,7,[2,5,47,701]⟩,
  ⟨335743,3,[2,3,11,5087]⟩,
  ⟨340129,7,[2,2,2,2,2,3,3,1181]⟩,
  ⟨341863,3,[2,3,227,251]⟩,
  ⟨370421,2,[2,2,5,18521]⟩,
  ⟨378179,2,[2,173,1093]⟩,
  ⟨381541,2,[2,2,3,5,6359]⟩,
  ⟨381713,3,[2,2,2,2,23857]⟩,
  ⟨389299,2,[2,3,7,13,23,31]⟩]

theorem good32 : rows32.all checks = true := by decide +kernel

#print axioms good32
end MathFleet.W406.LucasScalars
