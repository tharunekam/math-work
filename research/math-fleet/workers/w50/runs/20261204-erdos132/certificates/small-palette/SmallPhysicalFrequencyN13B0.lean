import SmallPhysicalFrequencyCore
namespace Erdos132.SmallPhysicalFrequencyN13B0
open Erdos132.SmallPhysicalFrequencies
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def row0 : Sample :=
  ⟨13,.triangular [(0,0),(2,2),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(3,0)] [1,3,4,7,9,12],0x5040b2010880844e82d94c021a2880856e228804280b29c8d164440d,[24,18,15,12,6,3],3,by decide +kernel⟩

def row1 : Sample :=
  ⟨13,.circular 13 13 false,0x10886888d1163445b1a225b1a21cb6344272d8d105396c68805396c688,[13,13,13,13,13,13],6,by decide +kernel⟩

def row2 : Sample :=
  ⟨13,.circular 12 12 true,0x90482882d1063441b1a20cb1a20b9634414e58d104a72c68820a72c688,[12,24,12,12,12,6],5,by decide +kernel⟩

def bank : List Sample := [row0,row1,row2]
theorem exact_size : bank.length=3 := by decide +kernel
#print axioms bank
#print axioms exact_size
end Erdos132.SmallPhysicalFrequencyN13B0
