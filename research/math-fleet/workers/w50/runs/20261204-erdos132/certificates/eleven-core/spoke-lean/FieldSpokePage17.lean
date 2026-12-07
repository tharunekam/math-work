import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5502_0 : Model := ⟨7, 0x248165b641688688, .linear (-1),
  [⟨4,0,0,0⟩,⟨1,0,0,0⟩,⟨3,0,0,0⟩,⟨7,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x94219,0x5884a,0x9113],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5502_0_covered : r5502_0.check=true := by decide +kernel
#print axioms r5502_0_covered

def r5503_0 : Model := ⟨7, 0x36db0c80114c1688, .linear (-4),
  [⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,6)], [⟨[0x1b2a0,0x624da,0x5081b,0x122c4],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x426a4],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5503_0_covered : r5503_0.check=true := by decide +kernel
#print axioms r5503_0_covered

def r5504_0 : Model := ⟨7, 0x24886884116c1688, .linear (-3),
  [⟨4,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨7,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0xcb711,0xc40ca,0x528d3,0x810a3,0x8a65c],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x5b2a3],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5504_0_covered : r5504_0.check=true := by decide +kernel
#print axioms r5504_0_covered

def r5505_0 : Model := ⟨7, 0x361a6da01a282688, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0xb660,0x99819,0x8b10b,0x192c4],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x89024],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5505_0_covered : r5505_0.check=true := by decide +kernel
#print axioms r5505_0_covered

def r5506_0 : Model := ⟨7, 0x369a6da01a282688, .quadratic 1 (-4),
  [⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨0,1,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x11b01b],⟨8,0,0,0⟩,⟨0,8,0,0⟩⟩,⟨[0x9291b,0x126e4],⟨-8,30,0,0⟩,⟨-1,4,0,0⟩⟩,⟨[0x89024],⟨-11,42,0,0⟩,⟨-1,4,0,0⟩⟩]⟩
theorem r5506_0_covered : r5506_0.check=true := by decide +kernel
#print axioms r5506_0_covered

def r5507_0 : Model := ⟨8, 0x6c2210282208288040000, .linear (-3),
  [⟨1,0,0,0⟩,⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x8130d1,0x880699,0xe3242,0x11960a,0x65c0ca,0x6c885a],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x8024d9],⟨36,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5507_0_covered : r5507_0.check=true := by decide +kernel
#print axioms r5507_0_covered

def r5508_0 : Model := ⟨8, 0x4924514d32514d00ca040, .linear (-3),
  [⟨7,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x2184a0],⟨36,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x2d04e2,0x689113,0x45a29c],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x2c20cc],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5508_0_covered : r5508_0.check=true := by decide +kernel
#print axioms r5508_0_covered

def r5509_0 : Model := ⟨8, 0x1060069065a6194d2240, .linear (-7),
  [⟨1,0,0,0⟩,⟨7,0,0,0⟩,⟨3,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x440311,0x4090a1,0x642843,0x60c40b,0x9004c],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5509_0_covered : r5509_0.check=true := by decide +kernel
#print axioms r5509_0_covered
end Erdos132.FieldSpoke.Data
