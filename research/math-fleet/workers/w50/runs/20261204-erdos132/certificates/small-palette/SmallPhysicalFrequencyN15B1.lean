import SmallPhysicalFrequencyCore
namespace Erdos132.SmallPhysicalFrequencyN15B1
open Erdos132.SmallPhysicalFrequencies
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def row0 : Sample :=
  ⟨15,.triangular [(0,0),(3,1),(-1,2),(-1,3),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x10020620c17900584c811429d01b4532086d14c84337322c036371a4400002d16dcba568e6220ce,[27,18,17,24,9,4,6],3,by decide +kernel⟩

def row1 : Sample :=
  ⟨15,.triangular [(0,0),(3,1),(-1,2),(-1,3),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x10020620c179005824028429d00b4532006d14c843373228036371a2400002d14dcba568e6620ce,[28,22,17,20,8,4,6],3,by decide +kernel⟩

def row2 : Sample :=
  ⟨15,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x10020620c179005824028264088429d00b68a64021b45320216371a2880002d14db9a568e64440e,[30,22,18,20,8,3,4],3,by decide +kernel⟩

def row3 : Sample :=
  ⟨15,.circular 15 15 false,0x2110d111a22c688d63446d63445dac688976b1a21cbb58d109cbb58d1053976b1a2014e5dac688,[15,15,15,15,15,15,15],7,by decide +kernel⟩

def bank : List Sample := [row0,row1,row2,row3]
theorem exact_size : bank.length=4 := by decide +kernel
#print axioms bank
#print axioms exact_size
end Erdos132.SmallPhysicalFrequencyN15B1
