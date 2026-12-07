module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows23 : List Entry := [
  ⟨20393,3,[2,2,2,2549]⟩,
  ⟨20443,2,[2,3,3407]⟩,
  ⟨20507,2,[2,10253]⟩,
  ⟨20983,3,[2,3,13,269]⟩,
  ⟨21491,2,[2,5,7,307]⟩,
  ⟨21523,2,[2,3,17,211]⟩,
  ⟨21841,11,[2,2,2,2,3,5,7,13]⟩,
  ⟨22111,6,[2,3,5,11,67]⟩,
  ⟨22381,10,[2,2,3,5,373]⟩,
  ⟨23201,3,[2,2,2,2,2,5,5,29]⟩,
  ⟨23399,17,[2,11699]⟩,
  ⟨23567,5,[2,11783]⟩,
  ⟨23671,3,[2,3,3,5,263]⟩,
  ⟨23687,5,[2,13,911]⟩,
  ⟨23857,5,[2,2,2,2,3,7,71]⟩,
  ⟨23911,6,[2,3,5,797]⟩]

theorem good23 : rows23.all checks = true := by decide +kernel

#print axioms good23
end MathFleet.W406.LucasScalars
