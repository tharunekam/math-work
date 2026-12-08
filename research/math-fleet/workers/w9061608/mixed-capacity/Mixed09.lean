import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed9
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨9,0x80000500000a0000140000280000500000a00001400002,0⟩
private def b1 : PackedBoard := ⟨9,0x80000500000a0000140000280000500000b00001400006,0⟩
private def b2 : PackedBoard := ⟨9,0x80000500000a0000140000280000500000b00001400006,1⟩
private def b3 : PackedBoard := ⟨9,0x80000500000a0000148000280000500000b00009400006,1⟩
private def b4 : PackedBoard := ⟨9,0x80000500000a2000140000280000500000b00011400006,1⟩
private def b5 : PackedBoard := ⟨9,0x80000500000a2000140000280000500000b00011400006,33⟩
private def b6 : PackedBoard := ⟨9,0x80000500000a2000160000280000d00000b00011400006,1⟩
private def b7 : PackedBoard := ⟨9,0x80000500000a0000144000280000500000b00001400026,0⟩
private def b8 : PackedBoard := ⟨9,0x80000500000a1000140000280000500000b00001400046,0⟩
private def b9 : PackedBoard := ⟨9,0x80000500000a1000140000280000500000b00001400046,34⟩
private def b10 : PackedBoard := ⟨9,0x80000500000a1000160000280000d00000b00001400046,2⟩
private def b11 : PackedBoard := ⟨9,0x80000500000a0000140000290000500000a00001400012,0⟩
private def b12 : PackedBoard := ⟨9,0x80000500000a0000140000290000500000a00001400012,1⟩
private def b13 : PackedBoard := ⟨9,0x88000500000a0000140000290004500000a00001400012,1⟩
private def b14 : PackedBoard := ⟨9,0xc0000500001a0000140000290000500000a00001400012,1⟩
private def b15 : PackedBoard := ⟨9,0x80000500000a0000144000290000500000a00001400032,0⟩
private def b16 : PackedBoard := ⟨9,0x81000500000a0000140000290000500000a00001400112,0⟩
private def b17 : PackedBoard := ⟨9,0x80000500000a0000144000280000500000a00001400022,0⟩
private def b18 : PackedBoard := ⟨9,0x81000500000a0000144000280000500000a00001400122,0⟩
private def b19 : PackedBoard := ⟨9,0x84000500000a0000144000280000500010a00001400022,0⟩
private def b20 : PackedBoard := ⟨9,0x84000500000a0000144000280000500010a00001400022,1⟩
private def b21 : PackedBoard := ⟨9,0x84000500000a0000144000280000500010b00001400026,0⟩
private def b22 : PackedBoard := ⟨9,0x90000500000a0000144001280000500000a00001400022,0⟩
private def b23 : PackedBoard := ⟨9,0xc0000500001a0000144000280000500000a00001400022,0⟩
private def b24 : PackedBoard := ⟨9,0x80000500000a1000140000280000500000a00001400042,0⟩
private def b25 : PackedBoard := ⟨9,0x80000500000a1000140000280000500000a00001400042,1⟩
private def b26 : PackedBoard := ⟨9,0x80000500000a1000140000280000500000a00001400042,33⟩
private def b27 : PackedBoard := ⟨9,0x80000500000a1000160000280000d00000a00001400042,1⟩
private def b28 : PackedBoard := ⟨9,0x80000500000a1000140000280000500000b00001400046,0⟩
private def b29 : PackedBoard := ⟨9,0x80000500000a1000144000280000500000a00001400062,0⟩
private def b30 : PackedBoard := ⟨9,0x81000500000a0000140000280000500000a00001400102,0⟩
private def b31 : PackedBoard := ⟨9,0x81000500000a0000140000280000500000a00001400102,1⟩
private def b32 : PackedBoard := ⟨9,0x81000500000a0000148000280000500000a00009400102,1⟩
private def b33 : PackedBoard := ⟨9,0x81000500000a2000140000280000500000a00011400102,1⟩
private def b34 : PackedBoard := ⟨9,0x81000500000a0000140000290000500000a00001400112,0⟩
private def b35 : PackedBoard := ⟨9,0x81000500000a0000144000280000500000a00001400122,0⟩

private theorem x3 : Excluded 9 b3 := by
  apply mixed_mark_step 9 b3 ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel)
  apply mixed_edge_step 9 (b3.confirmTwo 8) (by decide) ⟨4,by decide⟩ ⟨6,by decide⟩ [[8,7,6,5,1,0,2,3]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 9 ((b3.confirmTwo 8).addOld 4 6) ⟨3,by decide⟩ [[8,7,6,4,5,1,0,2]] (by decide +kernel)

private theorem x5 : Excluded 9 b5 := by
  exact mixed_short_row 9 b5 ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel)

private theorem x6 : Excluded 9 b6 := by
  apply mixed_mark_step 9 b6 ⟨4,by decide⟩ [[8,7,6,1,0,2,3,5]] (by decide +kernel)
  exact mixed_short_row 9 (b6.confirmTwo 4) ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel)

private theorem x4 : Excluded 9 b4 := by
  apply split 9 b4 ⟨5,by decide⟩ [[8,7,6,1,0,2,3,4,5]] (by decide +kernel) [b5,b6] (by decide +kernel)
  exact ⟨x5,⟨x6,True.intro⟩⟩

private theorem x2 : Excluded 9 b2 := by
  apply split 9 b2 ⟨1,by decide⟩ [[8,7,6,5,4,3,2,0,1]] (by decide +kernel) [b3,b4] (by decide +kernel)
  exact ⟨x3,⟨x4,True.intro⟩⟩

private theorem x7 : Excluded 9 b7 := by
  apply mixed_mark_step 9 b7 ⟨1,by decide⟩ [[8,7,6,5,4,3,2,0]] (by decide +kernel)
  apply mixed_mark_step 9 (b7.confirmTwo 1) ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel)
  apply mixed_edge_step 9 ((b7.confirmTwo 1).confirmTwo 8) (by decide) ⟨4,by decide⟩ ⟨6,by decide⟩ [[8,7,6,5,0,1,2,3]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 9 (((b7.confirmTwo 1).confirmTwo 8).addOld 4 6) ⟨3,by decide⟩ [[8,7,6,4,5,0,1,2]] (by decide +kernel)

private theorem x9 : Excluded 9 b9 := by
  exact copy 9 b5 b9 0x8398a418801 (by decide +kernel) x5

private theorem x10 : Excluded 9 b10 := by
  exact copy 9 b6 b10 0x8398a418801 (by decide +kernel) x6

private theorem x8 : Excluded 9 b8 := by
  apply mixed_mark_step 9 b8 ⟨1,by decide⟩ [[8,7,6,5,4,3,2,0]] (by decide +kernel)
  apply split 9 (b8.confirmTwo 1) ⟨5,by decide⟩ [[8,7,6,0,1,2,3,4,5]] (by decide +kernel) [b9,b10] (by decide +kernel)
  exact ⟨x9,⟨x10,True.intro⟩⟩

private theorem x1 : Excluded 9 b1 := by
  apply split 9 b1 ⟨0,by decide⟩ [[8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b2,b7,b8] (by decide +kernel)
  exact ⟨x2,⟨x7,⟨x8,True.intro⟩⟩⟩

private theorem x13 : Excluded 9 b13 := by
  apply mixed_mark_step 9 b13 ⟨2,by decide⟩ [[3,8,7,6,5,4,0,1]] (by decide +kernel)
  apply mixed_mark_step 9 (b13.confirmTwo 2) ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel)
  exact many_marks 9 ((b13.confirmTwo 2).confirmTwo 8) (by decide +kernel)

private theorem x14 : Excluded 9 b14 := by
  exact copy 9 b1 b14 0x8864298e8 (by decide +kernel) x1

private theorem x12 : Excluded 9 b12 := by
  apply split 9 b12 ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel) [b13,b14] (by decide +kernel)
  exact ⟨x13,⟨x14,True.intro⟩⟩

private theorem x15 : Excluded 9 b15 := by
  apply mixed_mark_step 9 b15 ⟨1,by decide⟩ [[8,7,6,5,0,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 9 (b15.confirmTwo 1) ⟨3,by decide⟩ [[8,7,6,5,4,0,1,2]] (by decide +kernel)
  exact mixed_short_row 9 ((b15.confirmTwo 1).confirmTwo 3) ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel)

private theorem x16 : Excluded 9 b16 := by
  apply mixed_mark_step 9 b16 ⟨1,by decide⟩ [[0,8,7,6,5,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 9 (b16.confirmTwo 1) ⟨3,by decide⟩ [[8,7,6,5,4,0,1,2]] (by decide +kernel)
  exact mixed_short_row 9 ((b16.confirmTwo 1).confirmTwo 3) ⟨5,by decide⟩ [[1,2,3,4,0,8,7,6]] (by decide +kernel)

private theorem x11 : Excluded 9 b11 := by
  apply split 9 b11 ⟨0,by decide⟩ [[8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b12,b15,b16] (by decide +kernel)
  exact ⟨x12,⟨x15,⟨x16,True.intro⟩⟩⟩

private theorem x18 : Excluded 9 b18 := by
  exact copy 9 b11 b18 0x110c8531d00 (by decide +kernel) x11

private theorem x20 : Excluded 9 b20 := by
  exact mixed_short_row 9 b20 ⟨1,by decide⟩ [[4,3,2,8,7,6,5,0]] (by decide +kernel)

private theorem x21 : Excluded 9 b21 := by
  exact copy 9 b1 b21 0x8398a418820 (by decide +kernel) x1

private theorem x19 : Excluded 9 b19 := by
  apply split 9 b19 ⟨0,by decide⟩ [[8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b20,b21] (by decide +kernel)
  exact ⟨x20,⟨x21,True.intro⟩⟩

private theorem x22 : Excluded 9 b22 := by
  exact copy 9 b11 b22 0x8864298e8 (by decide +kernel) x11

private theorem x23 : Excluded 9 b23 := by
  exact copy 9 b1 b23 0x8864298e8 (by decide +kernel) x1

private theorem x17 : Excluded 9 b17 := by
  apply split 9 b17 ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel) [b18,b19,b22,b23] (by decide +kernel)
  exact ⟨x18,⟨x19,⟨x22,⟨x23,True.intro⟩⟩⟩⟩

private theorem x26 : Excluded 9 b26 := by
  apply mixed_edge_step 9 b26 (by decide) ⟨8,by decide⟩ ⟨2,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 9 (b26.addOld 8 2) ⟨1,by decide⟩ [[5,4,3,2,8,7,6,0]] (by decide +kernel)

private theorem x27 : Excluded 9 b27 := by
  exact copy 9 b1 b27 0x83980110c85 (by decide +kernel) x1

private theorem x25 : Excluded 9 b25 := by
  apply split 9 b25 ⟨5,by decide⟩ [[8,7,6,0,1,2,3,4,5]] (by decide +kernel) [b26,b27] (by decide +kernel)
  exact ⟨x26,⟨x27,True.intro⟩⟩

private theorem x28 : Excluded 9 b28 := by
  exact copy 9 b8 b28 0x8398a418820 (by decide +kernel) x8

private theorem x29 : Excluded 9 b29 := by
  exact copy 9 b17 b29 0x8398a418820 (by decide +kernel) x17

private theorem x24 : Excluded 9 b24 := by
  apply split 9 b24 ⟨0,by decide⟩ [[8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b25,b28,b29] (by decide +kernel)
  exact ⟨x25,⟨x28,⟨x29,True.intro⟩⟩⟩

private theorem x32 : Excluded 9 b32 := by
  exact copy 9 b11 b32 0x41cc520c41 (by decide +kernel) x11

private theorem x33 : Excluded 9 b33 := by
  exact copy 9 b13 b33 0x520c4131d00 (by decide +kernel) x13

private theorem x31 : Excluded 9 b31 := by
  apply split 9 b31 ⟨1,by decide⟩ [[0,8,7,6,5,4,3,2,1]] (by decide +kernel) [b32,b33] (by decide +kernel)
  exact ⟨x32,⟨x33,True.intro⟩⟩

private theorem x34 : Excluded 9 b34 := by
  exact copy 9 b16 b34 0x8398a418820 (by decide +kernel) x16

private theorem x35 : Excluded 9 b35 := by
  exact copy 9 b17 b35 0x8398a418820 (by decide +kernel) x17

private theorem x30 : Excluded 9 b30 := by
  apply split 9 b30 ⟨0,by decide⟩ [[8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b31,b34,b35] (by decide +kernel)
  exact ⟨x31,⟨x34,⟨x35,True.intro⟩⟩⟩

private theorem x0 : Excluded 9 b0 := by
  apply split 9 b0 ⟨0,by decide⟩ [[8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b1,b11,b17,b24,b30] (by decide +kernel)
  exact ⟨x1,⟨x11,⟨x17,⟨x24,⟨x30,True.intro⟩⟩⟩⟩⟩

theorem root_excluded : Excluded 9 (PackedBoard.pack (pathDiagram 9)) := by
  change Excluded 9 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed9
