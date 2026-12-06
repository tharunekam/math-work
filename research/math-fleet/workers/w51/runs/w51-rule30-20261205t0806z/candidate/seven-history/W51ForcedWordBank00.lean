import W51ForcedWordLedger

namespace W51.ForcedWordBank00
open W51.ForcedWordLedger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def entries : List Entry := [
  ⟨1,0,1,0x1⟩,
  ⟨2,0,1,0x2⟩,
  ⟨3,0,5,0x6⟩,
  ⟨4,0,7,0xb⟩,
  ⟨5,0,8,0x18⟩,
  ⟨6,0,10,0x30⟩,
  ⟨1,1,0,0x1⟩,
  ⟨2,1,7,0x2⟩,
  ⟨3,1,7,0x2⟩,
  ⟨4,1,13,0x2⟩,
  ⟨5,1,19,0x10⟩,
  ⟨6,1,17,0x20⟩,
  ⟨1,2,3,0x1⟩,
  ⟨2,2,3,0x2⟩,
  ⟨3,2,10,0x2⟩,
  ⟨4,2,11,0xc⟩,
  ⟨5,2,12,0xc⟩,
  ⟨6,2,25,0x2⟩,
  ⟨1,3,0,0x1⟩,
  ⟨2,3,6,0x1⟩,
  ⟨3,3,6,0x1⟩,
  ⟨4,3,12,0x1⟩,
  ⟨5,3,18,0x8⟩,
  ⟨6,3,16,0x10⟩,
  ⟨1,4,1,0x1⟩,
  ⟨2,4,1,0x2⟩,
  ⟨3,4,7,0x3⟩,
  ⟨4,4,11,0x8⟩,
  ⟨5,4,17,0x4⟩,
  ⟨6,4,15,0x8⟩,
  ⟨1,5,0,0x1⟩,
  ⟨2,5,5,0x2⟩,
  ⟨3,5,15,0x1⟩,
  ⟨4,5,11,0x8⟩,
  ⟨5,5,17,0x4⟩,
  ⟨6,5,24,0x1⟩,
  ⟨1,6,2,0x1⟩,
  ⟨2,6,5,0x2⟩,
  ⟨3,6,5,0x4⟩,
  ⟨4,6,11,0x8⟩,
  ⟨5,6,17,0x4⟩,
  ⟨6,6,15,0x8⟩,
  ⟨1,7,0,0x1⟩,
  ⟨2,7,2,0x1⟩,
  ⟨3,7,9,0x1⟩,
  ⟨4,7,10,0x6⟩,
  ⟨5,7,11,0x6⟩,
  ⟨6,7,24,0x1⟩]

theorem checked : allChecked entries=true := by decide +kernel

#print axioms checked
end W51.ForcedWordBank00
