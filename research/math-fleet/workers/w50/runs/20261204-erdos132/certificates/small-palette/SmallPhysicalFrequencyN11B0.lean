import SmallPhysicalFrequencyCore
namespace Erdos132.SmallPhysicalFrequencyN11B0
open Erdos132.SmallPhysicalFrequencies
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def row0 : Sample :=
  ⟨11,.triangular [(2,0),(3,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(0,3),(1,3)] [1,3,4,7,9],0x100108260b2802112020d32220e14c02db451008,[21,13,10,9,2],3,by decide +kernel⟩

def row1 : Sample :=
  ⟨11,.triangular [(1,0),(3,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(0,3),(1,3)] [1,3,4,7,9],0x100108260b2802112020d32220e14c02e368b202,[20,12,10,10,3],3,by decide +kernel⟩

def row2 : Sample :=
  ⟨11,.triangular [(1,0),(2,0),(3,0),(0,1),(2,1),(3,1),(0,2),(1,2),(2,2),(0,3),(1,3)] [1,3,4,7,9],0x100108260b28021a6444e14c06da28822368b210,[18,12,10,12,3],2,by decide +kernel⟩

def row3 : Sample :=
  ⟨11,.circular 11 11 false,0x844344468891a21c8d109c8d105391a2014e4688,[11,11,11,11,11],5,by decide +kernel⟩

def bank : List Sample := [row0,row1,row2,row3]
theorem exact_size : bank.length=4 := by decide +kernel
#print axioms bank
#print axioms exact_size
end Erdos132.SmallPhysicalFrequencyN11B0
