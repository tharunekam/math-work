module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows28 : List Entry := [
  ⟨67453,2,[2,2,3,7,11,73]⟩,
  ⟨70451,6,[2,5,5,1409]⟩,
  ⟨71881,7,[2,2,2,3,5,599]⟩,
  ⟨72139,2,[2,3,11,1093]⟩,
  ⟨75347,2,[2,101,373]⟩,
  ⟨77849,3,[2,2,2,37,263]⟩,
  ⟨78163,3,[2,3,7,1861]⟩,
  ⟨79823,5,[2,107,373]⟩,
  ⟨81223,5,[2,3,13537]⟩,
  ⟨83641,7,[2,2,2,3,5,17,41]⟩,
  ⟨84437,2,[2,2,11,19,101]⟩,
  ⟨85447,3,[2,3,3,47,101]⟩,
  ⟨86579,2,[2,73,593]⟩,
  ⟨87691,7,[2,3,5,37,79]⟩,
  ⟨88643,2,[2,23,41,47]⟩,
  ⟨89821,2,[2,2,3,3,5,499]⟩]

theorem good28 : rows28.all checks = true := by decide +kernel

#print axioms good28
end MathFleet.W406.LucasScalars
