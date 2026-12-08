import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed7
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨7,0x20000140000280000500000a00001400002,0⟩
private def b1 : PackedBoard := ⟨7,0x20000140000280000500000b00001400006,0⟩
private def b2 : PackedBoard := ⟨7,0x20000140000280000500000b00001400006,1⟩
private def b3 : PackedBoard := ⟨7,0x20000148000280000500000b00009400006,1⟩
private def b4 : PackedBoard := ⟨7,0x22000140000280000500000b00011400006,1⟩
private def b5 : PackedBoard := ⟨7,0x22000140000280000500000b00011400006,9⟩
private def b6 : PackedBoard := ⟨7,0x22000160000280000d00000b00011400006,1⟩
private def b7 : PackedBoard := ⟨7,0x20000144000280000500000b00001400026,0⟩
private def b8 : PackedBoard := ⟨7,0x21000140000280000500000b00001400046,0⟩
private def b9 : PackedBoard := ⟨7,0x21000140000280000500000b00001400046,10⟩
private def b10 : PackedBoard := ⟨7,0x21000160000280000d00000b00001400046,2⟩
private def b11 : PackedBoard := ⟨7,0x20000140000290000500000a00001400012,0⟩
private def b12 : PackedBoard := ⟨7,0x20000140000290000500000a00001400012,1⟩
private def b13 : PackedBoard := ⟨7,0x20000140000290000500000a00001400012,9⟩
private def b14 : PackedBoard := ⟨7,0x20000160000290000d00000a00001400012,1⟩
private def b15 : PackedBoard := ⟨7,0x20000144000290000500000a00001400032,0⟩
private def b16 : PackedBoard := ⟨7,0x20000144000280000500000a00001400022,0⟩
private def b17 : PackedBoard := ⟨7,0x21000144000280000500000a00001400062,0⟩
private def b18 : PackedBoard := ⟨7,0x24000144000280000500004a00001400022,0⟩
private def b19 : PackedBoard := ⟨7,0x30000144000680000500000a00001400022,0⟩
private def b20 : PackedBoard := ⟨7,0x21000140000280000500000a00001400042,0⟩
private def b21 : PackedBoard := ⟨7,0x21000140000280000500000a00001400042,1⟩
private def b22 : PackedBoard := ⟨7,0x21000140000280000580000a00003400042,1⟩
private def b23 : PackedBoard := ⟨7,0x23000140000280000500000a00011400042,1⟩
private def b24 : PackedBoard := ⟨7,0x21000140000280000500000b00001400046,0⟩
private def b25 : PackedBoard := ⟨7,0x21000144000280000500000a00001400062,0⟩

private theorem x3 : Excluded 7 b3 := by
  apply mixed_mark_step 7 b3 ⟨6,by decide⟩ [[0,1,2,3,4,5]] (by decide +kernel)
  apply mixed_edge_step 7 (b3.confirmTwo 6) (by decide) ⟨4,by decide⟩ ⟨6,by decide⟩ [[6,5,1,0,2,3]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 7 ((b3.confirmTwo 6).addOld 4 6) ⟨3,by decide⟩ [[2,0,1,5,6,4]] (by decide +kernel)

private theorem x5 : Excluded 7 b5 := by
  exact mixed_short_row 7 b5 ⟨5,by decide⟩ [[6,1,0,2,3,4]] (by decide +kernel)

private theorem x6 : Excluded 7 b6 := by
  exact copy 7 b3 b6 0x106530440 (by decide +kernel) x3

private theorem x4 : Excluded 7 b4 := by
  apply split 7 b4 ⟨3,by decide⟩ [[2,0,1,6,5,4,3]] (by decide +kernel) [b5,b6] (by decide +kernel)
  exact ⟨x5,⟨x6,True.intro⟩⟩

private theorem x2 : Excluded 7 b2 := by
  apply split 7 b2 ⟨1,by decide⟩ [[6,5,4,3,2,0,1]] (by decide +kernel) [b3,b4] (by decide +kernel)
  exact ⟨x3,⟨x4,True.intro⟩⟩

private theorem x7 : Excluded 7 b7 := by
  apply mixed_mark_step 7 b7 ⟨1,by decide⟩ [[6,5,4,3,2,0]] (by decide +kernel)
  apply mixed_mark_step 7 (b7.confirmTwo 1) ⟨6,by decide⟩ [[0,1,2,3,4,5]] (by decide +kernel)
  apply mixed_edge_step 7 ((b7.confirmTwo 1).confirmTwo 6) (by decide) ⟨4,by decide⟩ ⟨6,by decide⟩ [[6,5,0,1,2,3]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 7 (((b7.confirmTwo 1).confirmTwo 6).addOld 4 6) ⟨3,by decide⟩ [[4,6,5,0,1,2]] (by decide +kernel)

private theorem x9 : Excluded 7 b9 := by
  exact copy 7 b5 b9 0x18a418801 (by decide +kernel) x5

private theorem x10 : Excluded 7 b10 := by
  exact copy 7 b4 b10 0x18a418801 (by decide +kernel) x4

private theorem x8 : Excluded 7 b8 := by
  apply mixed_mark_step 7 b8 ⟨1,by decide⟩ [[0,6,5,4,3,2]] (by decide +kernel)
  apply split 7 (b8.confirmTwo 1) ⟨3,by decide⟩ [[1,2,0,6,5,4,3]] (by decide +kernel) [b9,b10] (by decide +kernel)
  exact ⟨x9,⟨x10,True.intro⟩⟩

private theorem x1 : Excluded 7 b1 := by
  apply split 7 b1 ⟨0,by decide⟩ [[6,5,4,3,2,1,0]] (by decide +kernel) [b2,b7,b8] (by decide +kernel)
  exact ⟨x2,⟨x7,⟨x8,True.intro⟩⟩⟩

private theorem x13 : Excluded 7 b13 := by
  apply mixed_edge_step 7 b13 (by decide) ⟨6,by decide⟩ ⟨1,by decide⟩ [[0,1,2,3,4,5]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 7 (b13.addOld 6 1) ⟨5,by decide⟩ [[2,3,4,0,1,6]] (by decide +kernel)

private theorem x14 : Excluded 7 b14 := by
  apply mixed_mark_step 7 b14 ⟨2,by decide⟩ [[6,5,3,4,0,1]] (by decide +kernel)
  apply mixed_mark_step 7 (b14.confirmTwo 2) ⟨6,by decide⟩ [[0,1,2,3,4,5]] (by decide +kernel)
  exact many_marks 7 ((b14.confirmTwo 2).confirmTwo 6) (by decide +kernel)

private theorem x12 : Excluded 7 b12 := by
  apply split 7 b12 ⟨3,by decide⟩ [[6,5,4,0,1,2,3]] (by decide +kernel) [b13,b14] (by decide +kernel)
  exact ⟨x13,⟨x14,True.intro⟩⟩

private theorem x15 : Excluded 7 b15 := by
  apply mixed_mark_step 7 b15 ⟨1,by decide⟩ [[6,5,0,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 7 (b15.confirmTwo 1) ⟨3,by decide⟩ [[6,5,4,0,1,2]] (by decide +kernel)
  apply mixed_mark_step 7 ((b15.confirmTwo 1).confirmTwo 3) ⟨6,by decide⟩ [[0,1,2,3,4,5]] (by decide +kernel)
  exact many_marks 7 (((b15.confirmTwo 1).confirmTwo 3).confirmTwo 6) (by decide +kernel)

private theorem x11 : Excluded 7 b11 := by
  apply split 7 b11 ⟨0,by decide⟩ [[6,5,4,3,2,1,0]] (by decide +kernel) [b12,b15] (by decide +kernel)
  exact ⟨x12,⟨x15,True.intro⟩⟩

private theorem x17 : Excluded 7 b17 := by
  exact copy 7 b1 b17 0x443214c0 (by decide +kernel) x1

private theorem x18 : Excluded 7 b18 := by
  exact copy 7 b11 b18 0x22190a6 (by decide +kernel) x11

private theorem x19 : Excluded 7 b19 := by
  exact copy 7 b8 b19 0xc41014c4 (by decide +kernel) x8

private theorem x16 : Excluded 7 b16 := by
  apply split 7 b16 ⟨6,by decide⟩ [[0,1,2,3,4,5,6]] (by decide +kernel) [b17,b18,b19] (by decide +kernel)
  exact ⟨x17,⟨x18,⟨x19,True.intro⟩⟩⟩

private theorem x22 : Excluded 7 b22 := by
  exact copy 7 b1 b22 0xc520c41 (by decide +kernel) x1

private theorem x23 : Excluded 7 b23 := by
  exact copy 7 b16 b23 0x22190a6 (by decide +kernel) x16

private theorem x21 : Excluded 7 b21 := by
  apply split 7 b21 ⟨1,by decide⟩ [[0,6,5,4,3,2,1]] (by decide +kernel) [b22,b23] (by decide +kernel)
  exact ⟨x22,⟨x23,True.intro⟩⟩

private theorem x24 : Excluded 7 b24 := by
  exact copy 7 b8 b24 0x18a418820 (by decide +kernel) x8

private theorem x25 : Excluded 7 b25 := by
  exact copy 7 b16 b25 0x18a418820 (by decide +kernel) x16

private theorem x20 : Excluded 7 b20 := by
  apply split 7 b20 ⟨0,by decide⟩ [[6,5,4,3,2,1,0]] (by decide +kernel) [b21,b24,b25] (by decide +kernel)
  exact ⟨x21,⟨x24,⟨x25,True.intro⟩⟩⟩

private theorem x0 : Excluded 7 b0 := by
  apply split 7 b0 ⟨0,by decide⟩ [[6,5,4,3,2,1,0]] (by decide +kernel) [b1,b11,b16,b20] (by decide +kernel)
  exact ⟨x1,⟨x11,⟨x16,⟨x20,True.intro⟩⟩⟩⟩

theorem root_excluded : Excluded 7 (PackedBoard.pack (pathDiagram 7)) := by
  change Excluded 7 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed7
