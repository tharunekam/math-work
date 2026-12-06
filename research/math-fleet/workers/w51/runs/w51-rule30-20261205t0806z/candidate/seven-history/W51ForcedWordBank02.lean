import W51ForcedWordLedger

namespace W51.ForcedWordBank02
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨10,0,21,0x306⟩,
  ⟨11,0,32,0x60c⟩,
  ⟨10,1,34,0x10⟩,
  ⟨11,1,44,0x1⟩,
  ⟨10,2,18,0x300⟩,
  ⟨11,2,21,0x600⟩,
  ⟨10,3,33,0x8⟩,
  ⟨11,3,43,0x400⟩,
  ⟨10,4,32,0x4⟩,
  ⟨11,4,42,0x200⟩,
  ⟨10,5,32,0x4⟩,
  ⟨11,5,42,0x200⟩,
  ⟨10,6,32,0x4⟩,
  ⟨11,6,42,0x200⟩,
  ⟨10,7,19,0x201⟩,
  ⟨11,7,31,0x600⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank02
