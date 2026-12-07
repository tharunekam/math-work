import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5510_0 : Model := ⟨8, 0x5a203610600610280440, .quadratic (-3) 0,
  [⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨2,-1,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], []⟩
theorem r5510_0_covered : r5510_0.check=true := by decide +kernel
#print axioms r5510_0_covered

def r5511_0 : Model := ⟨8, 0x40900b299459201291248, .quadratic (-2) (-2),
  [⟨1,0,0,0⟩,⟨1,1,0,0⟩,⟨2,2,0,0⟩,⟨3,4,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], []⟩
theorem r5511_0_covered : r5511_0.check=true := by decide +kernel
#print axioms r5511_0_covered

def r5512_0 : Model := ⟨8, 0x4d268a451281291291248, .quadratic (-2) (-2),
  [⟨2,0,0,0⟩,⟨1,0,0,0⟩,⟨1,1,0,0⟩,⟨2,2,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], []⟩
theorem r5512_0_covered : r5512_0.check=true := by decide +kernel
#print axioms r5512_0_covered

def r5513_0 : Model := ⟨8, 0x2894da2d36500000da448, .cubic 1 (-2) (-1),
  [⟨1,0,0,0⟩,⟨2,1,0,0⟩,⟨4,0,-1,0⟩,⟨1,-1,1,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], []⟩
theorem r5513_0_covered : r5513_0.check=true := by decide +kernel
#print axioms r5513_0_covered

def r5514_0 : Model := ⟨8, 0x522d10ca61b64a4da448, .quadratic (-2) 0,
  [⟨4,0,0,0⟩,⟨2,1,0,0⟩,⟨2,-1,0,0⟩,⟨2,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x924924],⟨8,0,0,0⟩,⟨8,0,0,0⟩⟩]⟩
theorem r5514_0_covered : r5514_0.check=true := by decide +kernel
#print axioms r5514_0_covered

def r5515_0 : Model := ⟨8, 0x49345160a69a281058088, .linear (-3),
  [⟨7,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x6432a2,0x4cc413,0x29205c],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5515_0_covered : r5515_0.check=true := by decide +kernel
#print axioms r5515_0_covered

def r5516_0 : Model := ⟨8, 0xa4c86d340960a6d1088, .cubic 1 (-3) 0,
  [⟨1,0,0,0⟩,⟨2,1,0,0⟩,⟨-1,3,2,0⟩,⟨1,2,1,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x924924],⟨1,8,4,0⟩,⟨6,3,0,0⟩⟩]⟩
theorem r5516_0_covered : r5516_0.check=true := by decide +kernel
#print axioms r5516_0_covered

def r5517_0 : Model := ⟨8, 0x6db6930da0c34c149b088, .linear (-7),
  [⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,6,7),(1,2,6)], [⟨[0x8b6a1,0x41985a,0x99313,0x40b4cc],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5517_0_covered : r5517_0.check=true := by decide +kernel
#print axioms r5517_0_covered
end Erdos132.FieldSpoke.Data
