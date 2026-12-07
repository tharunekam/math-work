import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5418_0 : Model := ⟨6, 0xcb610290448, .linear (-1),
  [⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩], [(0,3,4),(1,3,5),(2,4,5),(0,1,4),(0,2,5),(1,2,3)], [⟨[0x21640,0x14219,0x198cb,0x1070b],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0xc11b],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5418_0_covered : r5418_0.check=true := by decide +kernel
#print axioms r5418_0_covered

def r5419_0 : Model := ⟨6, 0xd86c84d0448, .linear (-4),
  [⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩], [(2,3,4),(1,2,5),(0,3,5),(1,3,4),(0,4,5),(0,1,2)], [⟨[0x14e0,0xa71a,0xc09b,0x1684],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x8094,0xb424],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5419_0_covered : r5419_0.check=true := by decide +kernel
#print axioms r5419_0_covered

def r5421_0 : Model := ⟨6, 0x3601452448, .quadratic (-2) 0,
  [⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨2,-1,0,0⟩,⟨4,0,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x24924],⟨4,0,0,0⟩,⟨4,0,0,0⟩⟩]⟩
theorem r5421_0_covered : r5421_0.check=true := by decide +kernel
#print axioms r5421_0_covered

def r5422_0 : Model := ⟨6, 0x1a4c1292448, .quadratic (-3) 4,
  [⟨9,0,0,0⟩,⟨7,1,0,0⟩,⟨4,-2,0,0⟩,⟨13,-2,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], []⟩
theorem r5422_0_covered : r5422_0.check=true := by decide +kernel
#print axioms r5422_0_covered

def r5422_1 : Model := ⟨6, 0x1a4c1292448, .quadratic 5 0,
  [⟨9,0,0,0⟩,⟨2,1,0,0⟩,⟨5,-2,0,0⟩,⟨-4,-2,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], []⟩
theorem r5422_1_covered : r5422_1.check=true := by decide +kernel
#print axioms r5422_1_covered

def r5423_0 : Model := ⟨6, 0x83611292448, .linear (-1),
  [⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩], [(0,3,4),(1,3,5),(2,4,5),(0,1,4),(0,2,5),(1,2,3)], [⟨[0x1c219,0x23059,0x18cb,0x870b],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x2081b,0x411b],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5423_0_covered : r5423_0.check=true := by decide +kernel
#print axioms r5423_0_covered

def r5424_0 : Model := ⟨6, 0xc2419292448, .linear (-2),
  [⟨3,0,0,0⟩,⟨2,0,0,0⟩,⟨-1,0,0,0⟩,⟨-4,0,0,0⟩], [(1,2,5),(1,3,4),(0,3,5),(2,4,5),(0,1,4),(0,2,3)], []⟩
theorem r5424_0_covered : r5424_0.check=true := by decide +kernel
#print axioms r5424_0_covered

def r5425_0 : Model := ⟨6, 0xda4d9292448, .quadratic (-3) (-4),
  [⟨18,0,0,0⟩,⟨3,1,0,0⟩,⟨12,-2,0,0⟩,⟨6,-1,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x11464,0xa2a4],⟨1404,-288,0,0⟩,⟨156,-32,0,0⟩⟩,⟨[0x21864,0xc324],⟨540,-36,0,0⟩,⟨108,-18,0,0⟩⟩]⟩
theorem r5425_0_covered : r5425_0.check=true := by decide +kernel
#print axioms r5425_0_covered
end Erdos132.FieldSpoke.Data
