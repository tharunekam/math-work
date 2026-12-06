import W51ForcedWordLedger

namespace W51.ForcedWordBank01
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨7,0,19,0x60⟩,
  ⟨8,0,15,0xc0⟩,
  ⟨9,0,18,0x103⟩,
  ⟨7,1,25,0x10⟩,
  ⟨8,1,22,0xc0⟩,
  ⟨9,1,81,0x1⟩,
  ⟨7,2,34,0x40⟩,
  ⟨8,2,18,0xc⟩,
  ⟨9,2,25,0xe0⟩,
  ⟨7,3,24,0x8⟩,
  ⟨8,3,21,0x60⟩,
  ⟨9,3,80,0x100⟩,
  ⟨7,4,23,0x4⟩,
  ⟨8,4,20,0x30⟩,
  ⟨9,4,79,0x80⟩,
  ⟨7,5,23,0x4⟩,
  ⟨8,5,21,0xb1⟩,
  ⟨9,5,79,0x80⟩,
  ⟨7,6,23,0x4⟩,
  ⟨8,6,20,0x30⟩,
  ⟨9,6,79,0x80⟩,
  ⟨7,7,33,0x20⟩,
  ⟨8,7,17,0x6⟩,
  ⟨9,7,24,0x70⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank01
