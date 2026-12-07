import SmallPhysicalFrequencyCore
namespace Erdos132.SmallPhysicalFrequencyN14B6
open Erdos132.SmallPhysicalFrequencies
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def row0 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,-1),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x4031307201824141322210aa016d164021b499010b1c68a20001a29b734ace64440e,[25,19,15,17,8,3,4],3,by decide +kernel⟩

def row1 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x4008305a00824041322210a6016d144021b459010b1b68a20000a29b734ad664440e,[28,19,16,17,6,2,3],3,by decide +kernel⟩

def row2 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x4008188200b24021320210a7416d14c021b451010b1b88a20000b29b734ad164440e,[27,20,16,16,7,3,2],3,by decide +kernel⟩

def row3 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x4008188305e40161320450a7406d14c821b453210b1b8d220000b45b734ad1cc440e,[24,16,16,20,8,3,4],3,by decide +kernel⟩

def row4 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x4008188305e40160900a10a7402d14c801b453210b1b8d120000b453734ad1ccc40e,[25,20,15,17,7,3,4],3,by decide +kernel⟩

def row5 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,-1),(3,0)] [1,3,4,7,9,12,13],0xb040083a0b4c020a20208b2220e228805b68b200ba36d140040145373475acc840e,[27,18,16,18,5,3,4],3,by decide +kernel⟩

def row6 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(-1,3),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,0)] [1,3,4,7,9,12,13],0x4008305a00824041322210a6016d144021b459010cdc45300800a29b72cad664441e,[28,18,16,18,6,2,3],3,by decide +kernel⟩

def row7 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(2,2),(3,-1),(3,0)] [1,3,4,7,9,12,13],0xb0400811104c02ca20108b2021314e82dc4530086da2880804016536e475a2c8886,[28,19,16,18,6,2,2],3,by decide +kernel⟩

def row8 : Sample :=
  ⟨14,.triangular [(0,0),(3,1),(0,1),(0,2),(1,-1),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(2,2),(3,-1),(3,0)] [1,3,4,7,9,12,13],0xb0400811104c02ca20108b2020d664441c45300b6da288040401653ae475a2c8086,[29,19,16,18,5,2,2],3,by decide +kernel⟩

def row9 : Sample :=
  ⟨14,.circular 14 14 false,0x8443444688b1a2358d11758d112eb1a21cbac6884e5d634414e5d6344029cbac688,[14,14,14,14,14,14,7],7,by decide +kernel⟩

def row10 : Sample :=
  ⟨14,.circular 15 14 false,0x8443444688b1a2358d11b58d1176b1a225dac68872ed6344272ed634414e5dac688,[13,13,13,13,13,13,13],7,by decide +kernel⟩

def row11 : Sample :=
  ⟨14,.circular 13 13 true,0x904426428c8563216b190b6b190aed63214bb58c84e5dac6422e5dac64205cbb58c8,[13,13,13,13,13,13,13],7,by decide +kernel⟩

def bank : List Sample := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
theorem exact_size : bank.length=12 := by decide +kernel
#print axioms bank
#print axioms exact_size
end Erdos132.SmallPhysicalFrequencyN14B6
