import W51ForcedWordLedger

namespace W51.ForcedWordBank10
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨19,0,36,0x60000⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank10
