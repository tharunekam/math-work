import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5518_0 : Model := ⟨8, 0x6db6182d90186ca40b488, .linear (-4),
  [⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x8a2e0,0x2c051a,0x284413,0x21a89b,0xcb284],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x213094],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5518_0_covered : r5518_0.check=true := by decide +kernel
#print axioms r5518_0_covered

def r5519_0 : Model := ⟨8, 0x6db61869a01869921b488, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x996a0,0x40b859,0x4c031b,0x8b284],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5519_0_covered : r5519_0.check=true := by decide +kernel
#print axioms r5519_0_covered

def r5520_0 : Model := ⟨8, 0x2492084482806d141a688, .linear (-1),
  [⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x8b660,0x51b009,0x4c4659,0x4e02cb,0x992c4],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x4406e4],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5520_0_covered : r5520_0.check=true := by decide +kernel
#print axioms r5520_0_covered

def r5521_0 : Model := ⟨9, 0x4924514ca4db44848b4402d0440, .linear (-3),
  [⟨7,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,5),(6,7,8)], [⟨[0x32814e2,0x264a113,0x14d029c],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5521_0_covered : r5521_0.check=true := by decide +kernel
#print axioms r5521_0_covered

def r5522_0 : Model := ⟨9, 0x8960069a00945369b250653440, .cubic (-1) (-3) 0,
  [⟨3,0,0,0⟩,⟨2,1,0,0⟩,⟨4,0,-1,0⟩,⟨0,-1,1,0⟩], [(0,1,2),(3,4,5),(6,7,8)], [⟨[0x4924924],⟨27,0,0,0⟩,⟨27,0,0,0⟩⟩]⟩
theorem r5522_0_covered : r5522_0.check=true := by decide +kernel
#print axioms r5522_0_covered

def r5523_0 : Model := ⟨9, 0x2d26d04422824da44a493492008, .quadratic (-2) (-2),
  [⟨1,0,0,0⟩,⟨2,2,0,0⟩,⟨1,1,0,0⟩,⟨3,4,0,0⟩], [(0,1,3),(2,4,5),(6,7,8)], []⟩
theorem r5523_0_covered : r5523_0.check=true := by decide +kernel
#print axioms r5523_0_covered

def r5524_0 : Model := ⟨9, 0x6db61a0184db0d301b44a0d3288, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(6,7,8)], [⟨[0x45a660,0x20c9819,0x205910b,0x260425b,0x4ca2c4],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5524_0_covered : r5524_0.check=true := by decide +kernel
#print axioms r5524_0_covered
end Erdos132.FieldSpoke.Data
