import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5486_0 : Model := ⟨7, 0x10d84936c940b440, .cubic (-1) (-3) 0,
  [⟨3,0,0,0⟩,⟨2,1,0,0⟩,⟨0,-1,1,0⟩,⟨4,0,-1,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x124924],⟨27,0,0,0⟩,⟨27,0,0,0⟩⟩]⟩
theorem r5486_0_covered : r5486_0.check=true := by decide +kernel
#print axioms r5486_0_covered

def r5487_0 : Model := ⟨7, 0x1459253050093408, .linear (-1),
  [⟨7,0,0,0⟩,⟨1,0,0,0⟩,⟨3,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0xc0841],⟨36,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0xd16a1,0x5884b,0x8a21c],⟨432,0,0,0⟩,⟨48,0,0,0⟩⟩,⟨[0x19423],⟨624,0,0,0⟩,⟨48,0,0,0⟩⟩]⟩
theorem r5487_0_covered : r5487_0.check=true := by decide +kernel
#print axioms r5487_0_covered

def r5488_0 : Model := ⟨7, 0x12090414c9490048, .quadratic (-2) (-2),
  [⟨1,0,0,0⟩,⟨1,1,0,0⟩,⟨2,2,0,0⟩,⟨3,4,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], []⟩
theorem r5488_0_covered : r5488_0.check=true := by decide +kernel
#print axioms r5488_0_covered

def r5489_0 : Model := ⟨7, 0x36c36c22d02d1048, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x98d9],⟨36,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x8370a,0xa89b,0xd84c4],⟨432,0,0,0⟩,⟨48,0,0,0⟩⟩,⟨[0x8120c],⟨48,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x1a08c],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5489_0_covered : r5489_0.check=true := by decide +kernel
#print axioms r5489_0_covered

def r5490_0 : Model := ⟨7, 0x2492013482658448, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x432e0,0x5884a,0x1a312,0x834c4],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0xb311],⟨36,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x1940c],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5490_0_covered : r5490_0.check=true := by decide +kernel
#print axioms r5490_0_covered

def r5491_0 : Model := ⟨7, 0x2092699083698448, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,6),(0,3,5),(1,2,5),(0,4,5)], [⟨[0xc291,0xd210b,0xc9813,0x81484],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5491_0_covered : r5491_0.check=true := by decide +kernel
#print axioms r5491_0_covered

def r5492_0 : Model := ⟨7, 0x36d86d8211682448, .linear (-4),
  [⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0xa4e0,0x5071a,0x54413,0x6209b,0xb684],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x43094,0x58424],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5492_0_covered : r5492_0.check=true := by decide +kernel
#print axioms r5492_0_covered

def r5493_0 : Model := ⟨7, 0x24d20822db48a448, .quadratic (-3) 0,
  [⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨1,0,0,0⟩,⟨2,-1,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], []⟩
theorem r5493_0_covered : r5493_0.check=true := by decide +kernel
#print axioms r5493_0_covered
end Erdos132.FieldSpoke.Data
