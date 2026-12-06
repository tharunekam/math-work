import W51ForcedWordLedger

namespace W51.ForcedWordBank06
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨15,0,29,0x60c0⟩,
  ⟨15,1,78,0x8⟩,
  ⟨15,2,47,0xc⟩,
  ⟨15,3,77,0x4⟩,
  ⟨15,4,66,0x40⟩,
  ⟨15,5,76,0x2⟩,
  ⟨15,6,76,0x2⟩,
  ⟨15,7,46,0x6⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank06
