import E19FastPacked

/-! Full-support Erdős 19 pencil. Point 12 is the hub. Outer pair i is
{2i,2i+1}. Each completed line receives the sum modulo 13 of the labels of its
two outer vertices. The six hub colors are distinct. -/
namespace E19FullPencil
open E19Packed

def masks : List Nat := [4099, 4108, 4144, 4288, 4864, 7168]
def outerSum (m : Nat) : Nat := (((List.range 12).filter (fun v => m.testBit v)).sum) % 13

def code (ms : List Nat) := ms.foldr (fun m d => outerSum m + 16 * d) 0

theorem hub_colors : masks.map outerSum = [1,5,9,0,4,8] := by decide +kernel
theorem block_count : (keys masks).length = 66 := by decide +kernel

theorem packed_code : code (keys masks) = 0x76543210cb6543210cba3210cba9210cba98cba987ba9876876576544332840951 := by decide +kernel

set_option maxRecDepth 100000 in
theorem colored : good 13 (masks,code (keys masks)) = true := by
  apply Fast.quick_sound
  decide +kernel

end E19FullPencil
#print axioms E19FullPencil.hub_colors
#print axioms E19FullPencil.block_count
#print axioms E19FullPencil.packed_code
#print axioms E19FullPencil.colored
