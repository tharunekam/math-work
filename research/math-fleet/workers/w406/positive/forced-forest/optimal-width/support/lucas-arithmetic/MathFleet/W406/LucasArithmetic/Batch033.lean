module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows33 : List Entry := [
  ⟨390751,3,[2,3,5,5,5,521]⟩,
  ⟨397591,6,[2,3,5,29,457]⟩,
  ⟨397597,2,[2,2,3,17,1949]⟩,
  ⟨398417,3,[2,2,2,2,37,673]⟩,
  ⟨408923,2,[2,204461]⟩,
  ⟨409477,2,[2,2,3,34123]⟩,
  ⟨422707,2,[2,3,70451]⟩,
  ⟨435751,12,[2,3,5,5,5,7,83]⟩,
  ⟨455809,11,[2,2,2,2,2,2,2,3,1187]⟩,
  ⟨466409,3,[2,2,2,173,337]⟩,
  ⟨499711,3,[2,3,5,16657]⟩,
  ⟨524221,2,[2,2,3,5,8737]⟩,
  ⟨524287,3,[2,3,3,3,7,19,73]⟩,
  ⟨530833,5,[2,2,2,2,3,11059]⟩,
  ⟨532853,2,[2,2,133213]⟩,
  ⟨547619,2,[2,19,14411]⟩]

theorem good33 : rows33.all checks = true := by decide +kernel

#print axioms good33
end MathFleet.W406.LucasScalars
