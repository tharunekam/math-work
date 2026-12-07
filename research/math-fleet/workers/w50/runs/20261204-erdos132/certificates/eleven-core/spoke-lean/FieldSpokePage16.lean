import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5494_0 : Model := ⟨7, 0x36182c84d141a448, .cubic 1 (-1) (-2),
  [⟨7,0,0,0⟩,⟨7,7,0,0⟩,⟨0,0,7,0⟩,⟨2,1,1,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], []⟩
theorem r5494_0_covered : r5494_0.check=true := by decide +kernel
#print axioms r5494_0_covered

def r5495_0 : Model := ⟨7, 0x36d36d30d0293088, .linear (-7),
  [⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,6)], [⟨[0x42661,0xa2cc,0x4a024],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x136a1,0x8185a,0x11313,0x834cc],⟨243,0,0,0⟩,⟨27,0,0,0⟩⟩]⟩
theorem r5495_0_covered : r5495_0.check=true := by decide +kernel
#print axioms r5495_0_covered

def r5496_0 : Model := ⟨7, 0xda6da4c329b088, .quadratic (-1) (-1),
  [⟨1,0,0,0⟩,⟨3,4,0,0⟩,⟨2,3,0,0⟩,⟨1,1,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x9989a,0x8b513,0x5291b],⟨123,199,0,0⟩,⟨7,11,0,0⟩⟩]⟩
theorem r5496_0_covered : r5496_0.check=true := by decide +kernel
#print axioms r5496_0_covered

def r5497_0 : Model := ⟨7, 0x128b24b608280288, .quadratic (-2) (-2),
  [⟨1,0,0,0⟩,⟨1,1,0,0⟩,⟨2,2,0,0⟩,⟨3,4,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], []⟩
theorem r5497_0_covered : r5497_0.check=true := by decide +kernel
#print axioms r5497_0_covered

def r5498_0 : Model := ⟨7, 0x36d84d061b243488, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,6)], [⟨[0x116a0,0x83859,0x9831b,0x13284],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x8820c],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5498_0_covered : r5498_0.check=true := by decide +kernel
#print axioms r5498_0_covered

def r5499_0 : Model := ⟨7, 0x36586c301a283488, .linear (-4),
  [⟨3,0,0,0⟩,⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x94e0,0x4211a,0x42813,0x5c49b,0x9684],⟨27,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0x504e2,0x50694],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5499_0_covered : r5499_0.check=true := by decide +kernel
#print axioms r5499_0_covered

def r5500_0 : Model := ⟨7, 0x24d2082213283488, .quadratic (-3) 0,
  [⟨2,0,0,0⟩,⟨2,1,0,0⟩,⟨1,0,0,0⟩,⟨2,-1,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], []⟩
theorem r5500_0_covered : r5500_0.check=true := by decide +kernel
#print axioms r5500_0_covered

def r5501_0 : Model := ⟨7, 0xb4530d329b488, .linear (-7),
  [⟨3,0,0,0⟩,⟨7,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0xc9900],⟨156,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x59660,0x1006c9,0x8b819,0x9910b,0x4b2c4],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5501_0_covered : r5501_0.check=true := by decide +kernel
#print axioms r5501_0_covered
end Erdos132.FieldSpoke.Data
