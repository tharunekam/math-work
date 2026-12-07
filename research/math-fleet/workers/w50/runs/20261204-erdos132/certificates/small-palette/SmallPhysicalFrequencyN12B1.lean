import SmallPhysicalFrequencyCore
namespace Erdos132.SmallPhysicalFrequencyN12B1
open Erdos132.SmallPhysicalFrequencies
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def row0 : Sample :=
  ⟨12,.circular 12 12 false,0x10886888d1163444b1a21cb1a2139634414e58d100a72c688,[12,12,12,12,12,6],6,by decide +kernel⟩

def row1 : Sample :=
  ⟨12,.circular 12 11 true,0x90482882d1063441b1a20cb1a20b9634414e58d104a72c688,[10,21,10,10,10,5],5,by decide +kernel⟩

def row2 : Sample :=
  ⟨12,.circular 11 11 true,0x90502d031a06c681b6340cb6340b96c6814e5b1a04272d8d0,[11,11,11,11,11,11],6,by decide +kernel⟩

def bank : List Sample := [row0,row1,row2]
theorem exact_size : bank.length=3 := by decide +kernel
#print axioms bank
#print axioms exact_size
end Erdos132.SmallPhysicalFrequencyN12B1
