module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows40 : List Entry := [
  ⟨5636789,2,[2,2,29,48593]⟩,
  ⟨5947243,2,[2,3,7,141601]⟩,
  ⟨6058439,7,[2,109,27791]⟩,
  ⟨6076613,2,[2,2,1519153]⟩,
  ⟨6078851,2,[2,5,5,121577]⟩,
  ⟨6102101,3,[2,2,5,5,139,439]⟩,
  ⟨6152191,11,[2,3,5,11,103,181]⟩,
  ⟨6173003,2,[2,11,280591]⟩,
  ⟨6230527,33,[2,3,1038421]⟩,
  ⟨6267367,3,[2,3,3,7,49741]⟩,
  ⟨6433303,3,[2,3,29,36973]⟩,
  ⟨6492511,14,[2,3,3,5,72139]⟩,
  ⟨6647623,5,[2,3,1107937]⟩,
  ⟨6749383,3,[2,3,31,131,277]⟩,
  ⟨6782057,3,[2,2,2,23,29,31,41]⟩,
  ⟨7456483,2,[2,3,3,3,11,12553]⟩]

theorem good40 : rows40.all checks = true := by decide +kernel

#print axioms good40
end MathFleet.W406.LucasScalars
