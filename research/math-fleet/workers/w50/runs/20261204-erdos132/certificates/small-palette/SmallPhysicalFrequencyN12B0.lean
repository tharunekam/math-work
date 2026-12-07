import SmallPhysicalFrequencyCore
namespace Erdos132.SmallPhysicalFrequencyN12B0
open Erdos132.SmallPhysicalFrequencies
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def row0 : Sample :=
  ⟨12,.triangular [(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(0,3),(1,3)] [1,3,4,7,9],0x2002104c165004224041a64441c29805b68a20111b459010,[24,15,12,12,3],3,by decide +kernel⟩

def row1 : Sample :=
  ⟨12,.triangular [(0,0),(2,2),(-1,2),(-1,3),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1)] [1,3,4,7,9,12],0x2002104c165004224041c29805b45100040b29b8d32220cd,[23,15,12,12,3,1],4,by decide +kernel⟩

def row2 : Sample :=
  ⟨12,.triangular [(0,0),(2,2),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1)] [1,3,4,7,9,12],0x200b00820209d0594c021144041b88a2005016538d164440d,[22,15,13,10,4,2],3,by decide +kernel⟩

def row3 : Sample :=
  ⟨12,.triangular [(0,0),(2,2),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,-1),(2,0),(3,0)] [1,3,4,7,9,12],0x108b20840211d05b4c021944042b88a20150165391164440d,[19,16,12,10,6,3],4,by decide +kernel⟩

def row4 : Sample :=
  ⟨12,.triangular [(0,0),(2,2),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,2),(2,-1),(2,0),(2,1),(3,0)] [1,3,4,7,9,12],0x5040b440513a1b29821a28842b7122010a065391a2c440d,[18,12,15,12,6,3],4,by decide +kernel⟩

def row5 : Sample :=
  ⟨12,.triangular [(0,0),(3,1),(-1,2),(-1,4),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1)] [1,3,4,7,9,13],0x16080104c02510022c84252982db68901028a6e5ad566214d,[18,15,12,12,3,6],4,by decide +kernel⟩

def row6 : Sample :=
  ⟨12,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1)] [1,3,4,7,9,13],0x160801022209805944021164041b68a20028a6dcad564440d,[21,15,12,12,3,3],4,by decide +kernel⟩

def row7 : Sample :=
  ⟨12,.triangular [(0,0),(3,1),(-1,2),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,-1)] [1,3,4,7,9,13],0x80c140024215305c28021a24042b68a20204a6dcada64440d,[20,15,12,12,3,4],4,by decide +kernel⟩

def row8 : Sample :=
  ⟨12,.triangular [(0,0),(3,1),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(3,0)] [1,3,4,7,9,13],0xcb4082020888844c02d944021a2c80800514db91aac8885,[22,13,12,12,5,2],4,by decide +kernel⟩

def row9 : Sample :=
  ⟨12,.triangular [(0,0),(3,1),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,-1),(3,0)] [1,3,4,7,9,13],0x2004c1280089084a982dc28021b4480804094db91b4c8885,[22,13,12,12,5,2],4,by decide +kernel⟩

def row10 : Sample :=
  ⟨12,.triangular [(0,0),(3,1),(0,1),(0,2),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(3,-1),(3,0)] [1,3,4,7,9,13],0x2002104c165004224041c29805b45100040b29b91b459085,[23,15,12,12,3,1],4,by decide +kernel⟩

def row11 : Sample :=
  ⟨12,.circular 13 12 false,0x10886888d1163445b1a225b1a21cb6344272d8d105396c688,[11,11,11,11,11,11],6,by decide +kernel⟩

def bank : List Sample := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
theorem exact_size : bank.length=12 := by decide +kernel
#print axioms bank
#print axioms exact_size
end Erdos132.SmallPhysicalFrequencyN12B0
