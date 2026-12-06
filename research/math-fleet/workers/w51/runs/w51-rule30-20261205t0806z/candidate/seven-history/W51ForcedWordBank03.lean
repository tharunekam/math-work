import W51ForcedWordLedger

namespace W51.ForcedWordBank03
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨12,0,23,0xe06⟩,
  ⟨12,1,57,0x200⟩,
  ⟨12,2,46,0xc00⟩,
  ⟨12,3,56,0x100⟩,
  ⟨12,4,55,0x80⟩,
  ⟨12,5,55,0x80⟩,
  ⟨12,6,55,0x80⟩,
  ⟨12,7,45,0x600⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank03
