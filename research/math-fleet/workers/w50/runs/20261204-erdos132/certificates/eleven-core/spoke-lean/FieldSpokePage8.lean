import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5426_0 : Model := ⟨6, 0x180c3692448, .quadratic (-3) (-4),
  [⟨1,0,0,0⟩,⟨2,2,0,0⟩,⟨1,1,0,0⟩,⟨2,0,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x136a1,0x1a4e1],⟨2,1,0,0⟩,⟨1,0,0,0⟩⟩,⟨[0xa44c,0x1128c],⟨26,40,0,0⟩,⟨4,2,0,0⟩⟩]⟩
theorem r5426_0_covered : r5426_0.check=true := by decide +kernel
#print axioms r5426_0_covered

def r5427_0 : Model := ⟨6, 0x4360b692448, .linear (-3),
  [⟨4,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨7,0,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x21680,0xc4c0,0x1a859,0x13319,0x126e2],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x2368b,0x1c4cb],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5427_0_covered : r5427_0.check=true := by decide +kernel
#print axioms r5427_0_covered

def r5429_0 : Model := ⟨6, 0x192c34d2448, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩], [(1,2,5),(1,3,4),(0,2,4),(2,3,5),(0,4,5),(0,1,3)], [⟨[0xa840,0x90a],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x4449,0x20291,0x1110b,0xa813,0x9484],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5429_0_covered : r5429_0.check=true := by decide +kernel
#print axioms r5429_0_covered

def r5430_0 : Model := ⟨6, 0xc22126d2448, .quadratic (-3) 0,
  [⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨1,0,0,0⟩,⟨2,-1,0,0⟩], [(2,3,4),(1,2,5),(0,4,5),(0,3,5),(1,3,4),(0,1,2)], []⟩
theorem r5430_0_covered : r5430_0.check=true := by decide +kernel
#print axioms r5430_0_covered

def r5431_0 : Model := ⟨6, 0xb6424da448, .linear (-5),
  [⟨4,0,0,0⟩,⟨5,0,0,0⟩,⟨2,0,0,0⟩,⟨1,0,0,0⟩], [(1,2,5),(1,3,4),(0,2,3),(2,4,5),(0,3,5),(0,1,4)], [⟨[0x1980b,0xb10b],⟨128,0,0,0⟩,⟨16,0,0,0⟩⟩,⟨[0x949c],⟨36,0,0,0⟩,⟨4,0,0,0⟩⟩]⟩
theorem r5431_0_covered : r5431_0.check=true := by decide +kernel
#print axioms r5431_0_covered

def r5431_1 : Model := ⟨6, 0xb6424da448, .linear (-1),
  [⟨4,0,0,0⟩,⟨1,0,0,0⟩,⟨2,0,0,0⟩,⟨5,0,0,0⟩], [(0,3,4),(1,3,5),(2,4,5),(0,1,4),(0,2,5),(1,2,3)], [⟨[0x1b4a1],⟨36,0,0,0⟩,⟨4,0,0,0⟩⟩,⟨[0x1980b,0xb10b],⟨128,0,0,0⟩,⟨16,0,0,0⟩⟩]⟩
theorem r5431_1_covered : r5431_1.check=true := by decide +kernel
#print axioms r5431_1_covered

def r5432_0 : Model := ⟨6, 0xd36924da448, .quadratic (-1) 1,
  [⟨5,0,0,0⟩,⟨3,1,0,0⟩,⟨2,-1,0,0⟩,⟨3,-4,0,0⟩], [(0,3,5),(0,2,4),(1,3,4),(0,1,2),(2,3,5),(1,4,5)], [⟨[0x1454,0x8294],⟨25,-25,0,0⟩,⟨35,-55,0,0⟩⟩]⟩
theorem r5432_0_covered : r5432_0.check=true := by decide +kernel
#print axioms r5432_0_covered

def r5433_0 : Model := ⟨6, 0x1368264b448, .quadratic (-2) 0,
  [⟨4,0,0,0⟩,⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨2,-1,0,0⟩], [(2,3,4),(1,3,5),(1,2,4),(0,4,5),(0,2,5),(0,1,3)], [⟨[0x24924],⟨16,0,0,0⟩,⟨16,0,0,0⟩⟩]⟩
theorem r5433_0_covered : r5433_0.check=true := by decide +kernel
#print axioms r5433_0_covered
end Erdos132.FieldSpoke.Data
