import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5451_1 : Model := ⟨6, 0x3601452288, .linear (-1),
  [⟨4,0,0,0⟩,⟨1,0,0,0⟩,⟨5,0,0,0⟩,⟨8,0,0,0⟩], [(1,3,4),(1,2,5),(0,4,5),(2,3,4),(0,3,5),(0,1,2)], [⟨[0x24909,0x12264,0x94a4],⟨128,0,0,0⟩,⟨64,0,0,0⟩⟩]⟩
theorem r5451_1_covered : r5451_1.check=true := by decide +kernel
#print axioms r5451_1_covered

def r5452_0 : Model := ⟨6, 0xd84db44b288, .linear (-8),
  [⟨5,0,0,0⟩,⟨8,0,0,0⟩,⟨3,0,0,0⟩,⟨2,0,0,0⟩], [(1,3,4),(1,2,5),(0,3,5),(2,4,5),(0,1,4),(0,2,3)], [⟨[0x1131b,0x4663,0x385c],⟨720,0,0,0⟩,⟨60,0,0,0⟩⟩]⟩
theorem r5452_0_covered : r5452_0.check=true := by decide +kernel
#print axioms r5452_0_covered

def r5454_0 : Model := ⟨6, 0x5368a251488, .quadratic (-3) (-1),
  [⟨9,0,0,0⟩,⟨3,1,0,0⟩,⟨3,-2,0,0⟩,⟨0,-3,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x2449b,0x1291b],⟨405,297,0,0⟩,⟨0,-27,0,0⟩⟩]⟩
theorem r5454_0_covered : r5454_0.check=true := by decide +kernel
#print axioms r5454_0_covered

def r5454_1 : Model := ⟨6, 0x5368a251488, .quadratic (-3) (-1),
  [⟨9,0,0,0⟩,⟨1,2,0,0⟩,⟨4,-1,0,0⟩,⟨-3,3,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x2185b,0xc31b],⟨411,-177,0,0⟩,⟨-21,12,0,0⟩⟩]⟩
theorem r5454_1_covered : r5454_1.check=true := by decide +kernel
#print axioms r5454_1_covered

def r5455_0 : Model := ⟨6, 0x83292692488, .quadratic (-3) 0,
  [⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨1,0,0,0⟩,⟨2,-1,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], []⟩
theorem r5455_0_covered : r5455_0.check=true := by decide +kernel
#print axioms r5455_0_covered

def r5456_0 : Model := ⟨6, 0x182db488, .linear (-4),
  [⟨1,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨3,0,0,0⟩], [(1,3,4),(1,2,5),(0,4,5),(2,3,4),(0,3,5),(0,1,2)], [⟨[0xc480,0xa8d8,0xa71a,0x1908c,0x18214],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x18054],⟨36,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0xb094],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5456_0_covered : r5456_0.check=true := by decide +kernel
#print axioms r5456_0_covered

def r5457_0 : Model := ⟨6, 0x9a4c3050688, .quadratic (-1) (-2),
  [⟨1,0,0,0⟩,⟨2,2,0,0⟩,⟨1,2,0,0⟩,⟨1,1,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x24924],⟨6,14,0,0⟩,⟨4,8,0,0⟩⟩]⟩
theorem r5457_0_covered : r5457_0.check=true := by decide +kernel
#print axioms r5457_0_covered

def r5458_0 : Model := ⟨6, 0x5369b050688, .cubic 1 (-3) 0,
  [⟨1,0,0,0⟩,⟨1,2,1,0⟩,⟨-1,3,2,0⟩,⟨2,1,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x246c0],⟨-3,15,9,0⟩,⟨-3,9,6,0⟩⟩,⟨[0x24924],⟨-8,20,13,0⟩,⟨-3,9,6,0⟩⟩]⟩
theorem r5458_0_covered : r5458_0.check=true := by decide +kernel
#print axioms r5458_0_covered
end Erdos132.FieldSpoke.Data
