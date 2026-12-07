module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows18 : List Entry := [
  ⟨7867,3,[2,3,3,19,23]⟩,
  ⟨8081,3,[2,2,2,2,5,101]⟩,
  ⟨8161,7,[2,2,2,2,2,3,5,17]⟩,
  ⟨8191,17,[2,3,3,5,7,13]⟩,
  ⟨8219,2,[2,7,587]⟩,
  ⟨8273,3,[2,2,2,2,11,47]⟩,
  ⟨8377,5,[2,2,2,3,349]⟩,
  ⟨8513,5,[2,2,2,2,2,2,7,19]⟩,
  ⟨8737,5,[2,2,2,2,2,3,7,13]⟩,
  ⟨8867,2,[2,11,13,31]⟩,
  ⟨9187,3,[2,3,1531]⟩,
  ⟨9391,3,[2,3,5,313]⟩,
  ⟨9437,2,[2,2,7,337]⟩,
  ⟨9463,3,[2,3,19,83]⟩,
  ⟨9539,2,[2,19,251]⟩,
  ⟨9619,2,[2,3,7,229]⟩]

theorem good18 : rows18.all checks = true := by decide +kernel

#print axioms good18
end MathFleet.W406.LucasScalars
