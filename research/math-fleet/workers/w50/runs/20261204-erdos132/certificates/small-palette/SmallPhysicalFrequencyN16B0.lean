import SmallPhysicalFrequencyCore
namespace Erdos132.SmallPhysicalFrequencyN16B0
open Erdos132.SmallPhysicalFrequencies
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def row0 : Sample :=
  ⟨16,.triangular [(0,0),(3,1),(-1,2),(-1,3),(0,1),(0,2),(0,3),(1,-1),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x20040c410059201099010799110853a0bcd14c02c368a2014337314e806c6e229900000b29d6e5d2b4590220ce,[33,24,18,24,9,6,6],3,by decide +kernel⟩

def row1 : Sample :=
  ⟨16,.triangular [(0,0),(3,1),(-1,2),(-1,3),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x20040c4182f200b0480504c8110853a016d14c804368a64043373229806c6e345100000b4536e5d2b4732220ce,[33,24,20,24,9,4,6],3,by decide +kernel⟩

def bank : List Sample := [row0,row1]
theorem exact_size : bank.length=2 := by decide +kernel
#print axioms bank
#print axioms exact_size
end Erdos132.SmallPhysicalFrequencyN16B0
