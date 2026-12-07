import FieldSpoke

namespace Erdos132.FieldSpoke.Data
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def r5477_0 : Model := ⟨7, 0x14d80c0602081040, .quadratic (-3) 0,
  [⟨1,0,0,0⟩,⟨2,1,0,0⟩,⟨2,-1,0,0⟩,⟨2,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x11b280],⟨3,0,0,0⟩,⟨1,0,0,0⟩⟩,⟨[0x101219],⟨4,1,0,0⟩,⟨1,0,0,0⟩⟩,⟨[0x110093],⟨4,-1,0,0⟩,⟨1,0,0,0⟩⟩]⟩
theorem r5477_0_covered : r5477_0.check=true := by decide +kernel
#print axioms r5477_0_covered

def r5478_0 : Model := ⟨7, 0x260349a6d3412240, .linear (-7),
  [⟨4,0,0,0⟩,⟨7,0,0,0⟩,⟨1,0,0,0⟩,⟨3,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x59711,0xcb2a1,0x998ca,0xd425a,0xa08c,0x40454],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x4a404],⟨144,0,0,0⟩,⟨12,0,0,0⟩⟩]⟩
theorem r5478_0_covered : r5478_0.check=true := by decide +kernel
#print axioms r5478_0_covered

def r5479_0 : Model := ⟨7, 0x10906584ca052240, .quadratic (-1) (-2),
  [⟨1,0,0,0⟩,⟨1,1,0,0⟩,⟨1,2,0,0⟩,⟨2,2,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x124924],⟨1,1,0,0⟩,⟨2,0,0,0⟩⟩]⟩
theorem r5479_0_covered : r5479_0.check=true := by decide +kernel
#print axioms r5479_0_covered

def r5480_0 : Model := ⟨7, 0x249228b48a65a240, .linear (-3),
  [⟨7,0,0,0⟩,⟨3,0,0,0⟩,⟨1,0,0,0⟩,⟨4,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0xca10b,0xc8463,0x99294],⟨108,0,0,0⟩,⟨12,0,0,0⟩⟩,⟨[0x430d4,0x4069c],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5480_0_covered : r5480_0.check=true := by decide +kernel
#print axioms r5480_0_covered

def r5481_0 : Model := ⟨7, 0x30c34c16c329a240, .linear (-5),
  [⟨2,0,0,0⟩,⟨5,0,0,0⟩,⟨4,0,0,0⟩,⟨1,0,0,0⟩], [(0,1,2),(3,4,6),(0,3,5),(1,2,5),(0,4,5)], [⟨[0xc4cb,0xa85b],⟨128,0,0,0⟩,⟨16,0,0,0⟩⟩,⟨[0x9804c],⟨144,0,0,0⟩,⟨16,0,0,0⟩⟩]⟩
theorem r5481_0_covered : r5481_0.check=true := by decide +kernel
#print axioms r5481_0_covered

def r5482_0 : Model := ⟨7, 0x22c8040218080440, .quadratic (-3) 0,
  [⟨1,0,0,0⟩,⟨2,1,0,0⟩,⟨2,0,0,0⟩,⟨2,-1,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x11b4c0],⟨12,0,0,0⟩,⟨4,0,0,0⟩⟩,⟨[0x110209],⟨16,8,0,0⟩,⟨4,0,0,0⟩⟩,⟨[0x103091],⟨16,4,0,0⟩,⟨4,0,0,0⟩⟩]⟩
theorem r5482_0_covered : r5482_0.check=true := by decide +kernel
#print axioms r5482_0_covered

def r5484_0 : Model := ⟨7, 0x26434c325868a440, .cubic 1 (-3) 0,
  [⟨1,0,0,0⟩,⟨-1,3,2,0⟩,⟨2,1,0,0⟩,⟨1,2,1,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,2,6),(0,4,5)], [⟨[0x124924],⟨2,1,0,0⟩,⟨4,0,-1,0⟩⟩]⟩
theorem r5484_0_covered : r5484_0.check=true := by decide +kernel
#print axioms r5484_0_covered

def r5485_0 : Model := ⟨7, 0x124b04b25961a440, .linear (-1),
  [⟨4,0,0,0⟩,⟨1,0,0,0⟩,⟨7,0,0,0⟩,⟨3,0,0,0⟩], [(0,1,2),(3,4,5),(0,3,6),(1,4,6),(2,5,6)], [⟨[0x142d1,0x22699,0x1350a,0x1a662,0xc148c,0xc8054],⟨432,0,0,0⟩,⟨48,0,0,0⟩⟩,⟨[0xc9404],⟨36,0,0,0⟩,⟨3,0,0,0⟩⟩,⟨[0xb4d4],⟨39,0,0,0⟩,⟨3,0,0,0⟩⟩]⟩
theorem r5485_0_covered : r5485_0.check=true := by decide +kernel
#print axioms r5485_0_covered
end Erdos132.FieldSpoke.Data
