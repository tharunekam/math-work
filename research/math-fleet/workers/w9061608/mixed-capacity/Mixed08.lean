import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed8
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨8,0x100000a0000140000280000500000a00001400002,0⟩
private def b1 : PackedBoard := ⟨8,0x100000a0000140000280000500000b00001400006,0⟩
private def b2 : PackedBoard := ⟨8,0x100000a0000140000280000500000b00001400006,1⟩
private def b3 : PackedBoard := ⟨8,0x100000a0000148000280000500000b00009400006,1⟩
private def b4 : PackedBoard := ⟨8,0x100000a0000148000280000500000b00009400006,17⟩
private def b5 : PackedBoard := ⟨8,0x100000b0000148000680000500000b00009400006,1⟩
private def b6 : PackedBoard := ⟨8,0x100000a2000140000280000500000b00011400006,1⟩
private def b7 : PackedBoard := ⟨8,0x100000a0000144000280000500000b00001400026,0⟩
private def b8 : PackedBoard := ⟨8,0x100000a0000144000280000500000b00001400026,18⟩
private def b9 : PackedBoard := ⟨8,0x100000b0000144000680000500000b00001400026,2⟩
private def b10 : PackedBoard := ⟨8,0x100000a1000140000280000500000b00001400046,0⟩
private def b11 : PackedBoard := ⟨8,0x100000a0000140000290000500000a00001400012,0⟩
private def b12 : PackedBoard := ⟨8,0x100000a0000140000290000500000a00001400012,1⟩
private def b13 : PackedBoard := ⟨8,0x100000a0000140000290000500000a00001400012,9⟩
private def b14 : PackedBoard := ⟨8,0x108000a0000140000290000500000a00021400012,9⟩
private def b15 : PackedBoard := ⟨8,0x110000a0000140000290000500008a00001400012,9⟩
private def b16 : PackedBoard := ⟨8,0x180000a0000340000290000500000a00001400012,9⟩
private def b17 : PackedBoard := ⟨8,0x100000a0000160000290000d00000a00001400012,1⟩
private def b18 : PackedBoard := ⟨8,0x100000a0000144000290000500000a00001400032,0⟩
private def b19 : PackedBoard := ⟨8,0x100000a0000144000280000500000a00001400022,0⟩
private def b20 : PackedBoard := ⟨8,0x100000a0000144000280000500000a00001400022,1⟩
private def b21 : PackedBoard := ⟨8,0x100000a0000144000280000500000a00001400022,17⟩
private def b22 : PackedBoard := ⟨8,0x108000a0000144000280000500000a00021400022,17⟩
private def b23 : PackedBoard := ⟨8,0x110000a0000144000280000500008a00001400022,17⟩
private def b24 : PackedBoard := ⟨8,0x120000a0000144000280002500000a00001400022,17⟩
private def b25 : PackedBoard := ⟨8,0x100000a00001440002c0000500001a00001400022,1⟩
private def b26 : PackedBoard := ⟨8,0x100000b0000144000680000500000a00001400022,1⟩
private def b27 : PackedBoard := ⟨8,0x100000b0000144000680000500000a00001400022,9⟩
private def b28 : PackedBoard := ⟨8,0x100000b0000144000680000580000a00003400022,1⟩
private def b29 : PackedBoard := ⟨8,0x100000a0000144000280000500000b00001400026,0⟩
private def b30 : PackedBoard := ⟨8,0x100000a0000144000290000500000a00001400032,0⟩
private def b31 : PackedBoard := ⟨8,0x100000a1000144000280000500000a00001400062,0⟩
private def b32 : PackedBoard := ⟨8,0x100000a1000144000280000500000a00001400062,2⟩
private def b33 : PackedBoard := ⟨8,0x100000a1000144000280000580000a00003400062,0⟩
private def b34 : PackedBoard := ⟨8,0x100000a1000140000280000500000a00001400042,0⟩
private def b35 : PackedBoard := ⟨8,0x110000a1000140000280000500008a00001400042,0⟩
private def b36 : PackedBoard := ⟨8,0x120000a1000140000280002500000a00001400042,0⟩

private theorem x4 : Excluded 8 b4 := by
  exact mixed_short_row 8 b4 ⟨7,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel)

private theorem x5 : Excluded 8 b5 := by
  exact mixed_short_row 8 b5 ⟨7,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel)

private theorem x3 : Excluded 8 b3 := by
  apply split 8 b3 ⟨4,by decide⟩ [[7,6,5,1,0,2,3,4]] (by decide +kernel) [b4,b5] (by decide +kernel)
  exact ⟨x4,⟨x5,True.intro⟩⟩

private theorem x6 : Excluded 8 b6 := by
  apply mixed_mark_step 8 b6 ⟨7,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel)
  apply mixed_edge_step 8 (b6.confirmTwo 7) (by decide) ⟨5,by decide⟩ ⟨3,by decide⟩ [[7,6,1,0,2,3,4]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 8 ((b6.confirmTwo 7).addOld 5 3) ⟨4,by decide⟩ [[7,6,1,0,2,3,5]] (by decide +kernel)

private theorem x2 : Excluded 8 b2 := by
  apply split 8 b2 ⟨1,by decide⟩ [[7,6,5,4,3,2,0,1]] (by decide +kernel) [b3,b6] (by decide +kernel)
  exact ⟨x3,⟨x6,True.intro⟩⟩

private theorem x8 : Excluded 8 b8 := by
  exact copy 8 b4 b8 0x398a418801 (by decide +kernel) x4

private theorem x9 : Excluded 8 b9 := by
  exact copy 8 b5 b9 0x398a418801 (by decide +kernel) x5

private theorem x7 : Excluded 8 b7 := by
  apply mixed_mark_step 8 b7 ⟨1,by decide⟩ [[7,6,5,4,3,2,0]] (by decide +kernel)
  apply split 8 (b7.confirmTwo 1) ⟨4,by decide⟩ [[7,6,5,0,1,2,3,4]] (by decide +kernel) [b8,b9] (by decide +kernel)
  exact ⟨x8,⟨x9,True.intro⟩⟩

private theorem x10 : Excluded 8 b10 := by
  apply mixed_mark_step 8 b10 ⟨1,by decide⟩ [[7,6,5,4,3,2,0]] (by decide +kernel)
  apply mixed_mark_step 8 (b10.confirmTwo 1) ⟨7,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel)
  apply mixed_edge_step 8 ((b10.confirmTwo 1).confirmTwo 7) (by decide) ⟨5,by decide⟩ ⟨3,by decide⟩ [[7,6,0,1,2,3,4]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 8 (((b10.confirmTwo 1).confirmTwo 7).addOld 5 3) ⟨4,by decide⟩ [[7,6,0,1,2,3,5]] (by decide +kernel)

private theorem x1 : Excluded 8 b1 := by
  apply split 8 b1 ⟨0,by decide⟩ [[7,6,5,4,3,2,1,0]] (by decide +kernel) [b2,b7,b10] (by decide +kernel)
  exact ⟨x2,⟨x7,⟨x10,True.intro⟩⟩⟩

private theorem x14 : Excluded 8 b14 := by
  apply mixed_edge_step 8 b14 (by decide) ⟨2,by decide⟩ ⟨7,by decide⟩ [[0,1,7,6,5,4,3]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 8 (b14.addOld 2 7) ⟨6,by decide⟩ [[0,1,7,2,3,4,5]] (by decide +kernel)

private theorem x15 : Excluded 8 b15 := by
  exact copy 8 b14 b15 0x398a400443 (by decide +kernel) x14

private theorem x16 : Excluded 8 b16 := by
  exact copy 8 b1 b16 0x443214c7 (by decide +kernel) x1

private theorem x13 : Excluded 8 b13 := by
  apply split 8 b13 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel) [b14,b15,b16] (by decide +kernel)
  exact ⟨x14,⟨x15,⟨x16,True.intro⟩⟩⟩

private theorem x17 : Excluded 8 b17 := by
  apply mixed_mark_step 8 b17 ⟨2,by decide⟩ [[7,6,5,3,4,0,1]] (by decide +kernel)
  apply mixed_edge_step 8 (b17.confirmTwo 2) (by decide) ⟨7,by decide⟩ ⟨1,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 8 ((b17.confirmTwo 2).addOld 7 1) ⟨6,by decide⟩ [[2,3,5,4,0,1,7]] (by decide +kernel)

private theorem x12 : Excluded 8 b12 := by
  apply split 8 b12 ⟨3,by decide⟩ [[7,6,5,4,0,1,2,3]] (by decide +kernel) [b13,b17] (by decide +kernel)
  exact ⟨x13,⟨x17,True.intro⟩⟩

private theorem x18 : Excluded 8 b18 := by
  apply mixed_mark_step 8 b18 ⟨1,by decide⟩ [[7,6,5,0,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 8 (b18.confirmTwo 1) ⟨3,by decide⟩ [[7,6,5,4,0,1,2]] (by decide +kernel)
  apply mixed_edge_step 8 ((b18.confirmTwo 1).confirmTwo 3) (by decide) ⟨7,by decide⟩ ⟨2,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 8 (((b18.confirmTwo 1).confirmTwo 3).addOld 7 2) ⟨6,by decide⟩ [[3,4,5,0,1,2,7]] (by decide +kernel)

private theorem x11 : Excluded 8 b11 := by
  apply split 8 b11 ⟨0,by decide⟩ [[7,6,5,4,3,2,1,0]] (by decide +kernel) [b12,b18] (by decide +kernel)
  exact ⟨x12,⟨x18,True.intro⟩⟩

private theorem x22 : Excluded 8 b22 := by
  exact copy 8 b11 b22 0x10c8531c20 (by decide +kernel) x11

private theorem x23 : Excluded 8 b23 := by
  apply mixed_edge_step 8 b23 (by decide) ⟨6,by decide⟩ ⟨2,by decide⟩ [[3,4,5,0,1,2,7]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 8 (b23.addOld 6 2) ⟨7,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel)

private theorem x24 : Excluded 8 b24 := by
  exact copy 8 b11 b24 0x443214c7 (by decide +kernel) x11

private theorem x21 : Excluded 8 b21 := by
  apply split 8 b21 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel) [b22,b23,b24] (by decide +kernel)
  exact ⟨x22,⟨x23,⟨x24,True.intro⟩⟩⟩

private theorem x25 : Excluded 8 b25 := by
  exact copy 8 b1 b25 0x398a008864 (by decide +kernel) x1

private theorem x27 : Excluded 8 b27 := by
  apply mixed_edge_step 8 b27 (by decide) ⟨7,by decide⟩ ⟨1,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 8 (b27.addOld 7 1) ⟨2,by decide⟩ [[0,1,7,6,5,4,3]] (by decide +kernel)

private theorem x28 : Excluded 8 b28 := by
  exact copy 8 b1 b28 0x3988500443 (by decide +kernel) x1

private theorem x26 : Excluded 8 b26 := by
  apply split 8 b26 ⟨3,by decide⟩ [[7,6,4,5,0,1,2,3]] (by decide +kernel) [b27,b28] (by decide +kernel)
  exact ⟨x27,⟨x28,True.intro⟩⟩

private theorem x20 : Excluded 8 b20 := by
  apply split 8 b20 ⟨4,by decide⟩ [[7,6,5,0,1,2,3,4]] (by decide +kernel) [b21,b25,b26] (by decide +kernel)
  exact ⟨x21,⟨x25,⟨x26,True.intro⟩⟩⟩

private theorem x29 : Excluded 8 b29 := by
  exact copy 8 b7 b29 0x398a418820 (by decide +kernel) x7

private theorem x30 : Excluded 8 b30 := by
  exact copy 8 b18 b30 0x398a418820 (by decide +kernel) x18

private theorem x32 : Excluded 8 b32 := by
  exact copy 8 b26 b32 0x3980520c41 (by decide +kernel) x26

private theorem x33 : Excluded 8 b33 := by
  exact copy 8 b1 b33 0x3980520c41 (by decide +kernel) x1

private theorem x31 : Excluded 8 b31 := by
  apply split 8 b31 ⟨1,by decide⟩ [[7,6,0,5,4,3,2,1]] (by decide +kernel) [b32,b33] (by decide +kernel)
  exact ⟨x32,⟨x33,True.intro⟩⟩

private theorem x19 : Excluded 8 b19 := by
  apply split 8 b19 ⟨0,by decide⟩ [[7,6,5,4,3,2,1,0]] (by decide +kernel) [b20,b29,b30,b31] (by decide +kernel)
  exact ⟨x20,⟨x29,⟨x30,⟨x31,True.intro⟩⟩⟩⟩

private theorem x35 : Excluded 8 b35 := by
  exact copy 8 b19 b35 0x443214c7 (by decide +kernel) x19

private theorem x36 : Excluded 8 b36 := by
  exact copy 8 b11 b36 0x443214c7 (by decide +kernel) x11

private theorem x34 : Excluded 8 b34 := by
  apply split 8 b34 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,7]] (by decide +kernel) [b35,b36] (by decide +kernel)
  exact ⟨x35,⟨x36,True.intro⟩⟩

private theorem x0 : Excluded 8 b0 := by
  apply split 8 b0 ⟨0,by decide⟩ [[7,6,5,4,3,2,1,0]] (by decide +kernel) [b1,b11,b19,b34] (by decide +kernel)
  exact ⟨x1,⟨x11,⟨x19,⟨x34,True.intro⟩⟩⟩⟩

theorem root_excluded : Excluded 8 (PackedBoard.pack (pathDiagram 8)) := by
  change Excluded 8 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed8
