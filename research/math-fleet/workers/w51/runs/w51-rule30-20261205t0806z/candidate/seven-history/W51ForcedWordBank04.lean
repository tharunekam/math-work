import W51ForcedWordLedger

namespace W51.ForcedWordBank04
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨13,0,37,0x1800⟩,
  ⟨13,1,50,0x800⟩,
  ⟨13,2,59,0x80⟩,
  ⟨13,3,49,0x400⟩,
  ⟨13,4,48,0x200⟩,
  ⟨13,5,48,0x200⟩,
  ⟨13,6,48,0x200⟩,
  ⟨13,7,90,0x1000⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank04
