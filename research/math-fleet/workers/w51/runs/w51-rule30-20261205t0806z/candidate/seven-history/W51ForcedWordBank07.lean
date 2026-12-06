import W51ForcedWordLedger

namespace W51.ForcedWordBank07
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨16,0,46,0xc000⟩,
  ⟨16,1,107,0x800⟩,
  ⟨16,2,36,0x10⟩,
  ⟨16,3,106,0x400⟩,
  ⟨16,4,105,0x200⟩,
  ⟨16,5,105,0x200⟩,
  ⟨16,6,105,0x200⟩,
  ⟨16,7,35,0x8⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank07
