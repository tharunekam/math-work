import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed6
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨6,0x40000280000500000a00001400002,0⟩
private def b1 : PackedBoard := ⟨6,0x40000280000500000b00001400006,0⟩
private def b2 : PackedBoard := ⟨6,0x40000280000500000b00001400006,1⟩
private def b3 : PackedBoard := ⟨6,0x44000280000500000b00001400026,0⟩
private def b4 : PackedBoard := ⟨6,0x40000290000500000a00001400012,0⟩
private def b5 : PackedBoard := ⟨6,0x40000290000500000a00001400012,1⟩
private def b6 : PackedBoard := ⟨6,0x44000290000500000a00001400032,0⟩
private def b7 : PackedBoard := ⟨6,0x44000280000500000a00001400022,0⟩
private def b8 : PackedBoard := ⟨6,0x44000280000500000a00001400022,1⟩
private def b9 : PackedBoard := ⟨6,0x44000280000580000a00003400022,1⟩
private def b10 : PackedBoard := ⟨6,0x4c000280000500000a00009400022,1⟩
private def b11 : PackedBoard := ⟨6,0x44000280000500000b00001400026,0⟩
private def b12 : PackedBoard := ⟨6,0x44000290000500000a00001400032,0⟩

private theorem x2 : Excluded 6 b2 := by
  apply mixed_edge_step 6 b2 (by decide) ⟨1,by decide⟩ ⟨5,by decide⟩ [[5,4,3,2,0]] (by decide +kernel) (by decide +kernel)
  apply mixed_mark_step 6 (b2.addOld 1 5) ⟨3,by decide⟩ [[2,0,1,5,4]] (by decide +kernel)
  apply mixed_mark_step 6 ((b2.addOld 1 5).confirmTwo 3) ⟨4,by decide⟩ [[5,1,0,2,3]] (by decide +kernel)
  apply mixed_mark_step 6 (((b2.addOld 1 5).confirmTwo 3).confirmTwo 4) ⟨5,by decide⟩ [[0,1,2,3,4]] (by decide +kernel)
  exact many_marks 6 ((((b2.addOld 1 5).confirmTwo 3).confirmTwo 4).confirmTwo 5) (by decide +kernel)

private theorem x3 : Excluded 6 b3 := by
  apply mixed_mark_step 6 b3 ⟨1,by decide⟩ [[0,5,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 6 (b3.confirmTwo 1) ⟨3,by decide⟩ [[1,2,0,5,4]] (by decide +kernel)
  apply mixed_mark_step 6 ((b3.confirmTwo 1).confirmTwo 3) ⟨4,by decide⟩ [[5,0,1,2,3]] (by decide +kernel)
  apply mixed_mark_step 6 (((b3.confirmTwo 1).confirmTwo 3).confirmTwo 4) ⟨5,by decide⟩ [[0,1,2,3,4]] (by decide +kernel)
  exact many_marks 6 ((((b3.confirmTwo 1).confirmTwo 3).confirmTwo 4).confirmTwo 5) (by decide +kernel)

private theorem x1 : Excluded 6 b1 := by
  apply split 6 b1 ⟨0,by decide⟩ [[5,4,3,2,1,0]] (by decide +kernel) [b2,b3] (by decide +kernel)
  exact ⟨x2,⟨x3,True.intro⟩⟩

private theorem x5 : Excluded 6 b5 := by
  apply mixed_mark_step 6 b5 ⟨5,by decide⟩ [[0,1,2,3,4]] (by decide +kernel)
  apply mixed_edge_step 6 (b5.confirmTwo 5) (by decide) ⟨3,by decide⟩ ⟨5,by decide⟩ [[5,4,0,1,2]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 6 ((b5.confirmTwo 5).addOld 3 5) ⟨1,by decide⟩ [[0,4,5,3,2]] (by decide +kernel)

private theorem x6 : Excluded 6 b6 := by
  exact copy 6 b1 b6 0x22190a0 (by decide +kernel) x1

private theorem x4 : Excluded 6 b4 := by
  apply split 6 b4 ⟨0,by decide⟩ [[5,4,3,2,1,0]] (by decide +kernel) [b5,b6] (by decide +kernel)
  exact ⟨x5,⟨x6,True.intro⟩⟩

private theorem x9 : Excluded 6 b9 := by
  exact copy 6 b1 b9 0x520c41 (by decide +kernel) x1

private theorem x10 : Excluded 6 b10 := by
  exact copy 6 b4 b10 0x110c85 (by decide +kernel) x4

private theorem x8 : Excluded 6 b8 := by
  apply split 6 b8 ⟨1,by decide⟩ [[0,5,4,3,2,1]] (by decide +kernel) [b9,b10] (by decide +kernel)
  exact ⟨x9,⟨x10,True.intro⟩⟩

private theorem x11 : Excluded 6 b11 := by
  exact copy 6 b3 b11 0xa418820 (by decide +kernel) x3

private theorem x12 : Excluded 6 b12 := by
  exact copy 6 b4 b12 0xa418820 (by decide +kernel) x4

private theorem x7 : Excluded 6 b7 := by
  apply split 6 b7 ⟨0,by decide⟩ [[5,4,3,2,1,0]] (by decide +kernel) [b8,b11,b12] (by decide +kernel)
  exact ⟨x8,⟨x11,⟨x12,True.intro⟩⟩⟩

private theorem x0 : Excluded 6 b0 := by
  apply split 6 b0 ⟨0,by decide⟩ [[5,4,3,2,1,0]] (by decide +kernel) [b1,b4,b7] (by decide +kernel)
  exact ⟨x1,⟨x4,⟨x7,True.intro⟩⟩⟩

theorem root_excluded : Excluded 6 (PackedBoard.pack (pathDiagram 6)) := by
  change Excluded 6 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed6
