import Capacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Examples
open W402.LongestPath.Fixed.LocalCertificate

private def board7 : PackedBoard := ⟨21,0x80008500000a0000140000280000502000a0000140000280000500000a00001400002c0020500001a0000148000284000500000b00009400006,17⟩
set_option maxRecDepth 10000 in
theorem e7 : Excluded 21 board7 := by
  apply spanning_named_excluded 21 board7 (by decide) [9]
  exact Or.inr (Or.inl (by decide +kernel))

private def board1888 : PackedBoard := ⟨21,0x80100500000a0000140000280000500000a0000144000280000500000a0000144102280000500000a0000148002280000500000b00009400006,1⟩
set_option maxRecDepth 10000 in
theorem e1888 : Excluded 21 board1888 := by
  apply spanning_named_excluded 21 board1888 (by decide) [7]
  exact Or.inr (Or.inr (Or.inr ⟨7,by decide +kernel,8,by decide +kernel,by decide +kernel⟩))

private def board1912 : PackedBoard := ⟨21,0x84000500000a0000140000280000510010a0000144000280000500008a0000144002280000500000a0000148002280000500000b00009400006,1⟩
set_option maxRecDepth 10000 in
theorem e1912 : Excluded 21 board1912 := by
  apply spanning_named_excluded 21 board1912 (by decide) [3,6]
  exact Or.inr (Or.inl (by decide +kernel))

private def board2602 : PackedBoard := ⟨21,0x80000500000a0200144000280000500000a0000148002280000500000a1010940000280000500000a0000148004280000500000b00009400006,1⟩
set_option maxRecDepth 10000 in
theorem e2602 : Excluded 21 board2602 := by
  apply spanning_named_excluded 21 board2602 (by decide) []
  exact Or.inl ⟨20,Finset.mem_univ _,by decide +kernel⟩

private def board18039 : PackedBoard := ⟨21,0x80000500000a0000140000280000500000a00001400002c0000500801a0000140000280000500000a0000144000280000500000b00201400026,16⟩
set_option maxRecDepth 10000 in
theorem e18039 : Excluded 21 board18039 := by
  apply spanning_named_excluded 21 board18039 (by decide) [3]
  exact Or.inr (Or.inr (Or.inl ⟨3,by decide +kernel,4,by decide +kernel,by decide +kernel⟩))

private def board40478 : PackedBoard := ⟨21,0x80010500000a0000140000280000500100a0000140000280000500000a0000140400280000500000a0000145000280000500800a00001400222,0⟩
set_option maxRecDepth 10000 in
theorem e40478 : Excluded 21 board40478 := by
  apply spanning_named_excluded 21 board40478 (by decide) [3,8,13]
  exact Or.inr (Or.inl (by decide +kernel))

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Examples
