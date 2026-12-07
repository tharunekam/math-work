module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows31 : List Entry := [
  ⟨174763,17,[2,3,3,7,19,73]⟩,
  ⟨193433,3,[2,2,2,24179]⟩,
  ⟨193877,2,[2,2,19,2551]⟩,
  ⟨204461,3,[2,2,5,10223]⟩,
  ⟨210943,3,[2,3,3,11719]⟩,
  ⟨215443,2,[2,3,3,11969]⟩,
  ⟨220403,2,[2,7,7,13,173]⟩,
  ⟨228013,2,[2,2,3,19001]⟩,
  ⟨234319,6,[2,3,7,7,797]⟩,
  ⟨243701,3,[2,2,5,5,2437]⟩,
  ⟨262111,13,[2,3,5,8737]⟩,
  ⟨268757,2,[2,2,67189]⟩,
  ⟨271969,14,[2,2,2,2,2,3,2833]⟩,
  ⟨272683,2,[2,3,3,15149]⟩,
  ⟨280591,3,[2,3,5,47,199]⟩,
  ⟨283111,3,[2,3,5,9437]⟩]

theorem good31 : rows31.all checks = true := by decide +kernel

#print axioms good31
end MathFleet.W406.LucasScalars
