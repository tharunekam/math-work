import W51ForcedWordLedger

namespace W51.ForcedWordBank05
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨14,0,27,0x3000⟩,
  ⟨14,1,116,0x10⟩,
  ⟨14,2,41,0x2000⟩,
  ⟨14,3,115,0x8⟩,
  ⟨14,4,114,0x4⟩,
  ⟨14,5,114,0x4⟩,
  ⟨14,6,114,0x4⟩,
  ⟨14,7,40,0x1000⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank05
