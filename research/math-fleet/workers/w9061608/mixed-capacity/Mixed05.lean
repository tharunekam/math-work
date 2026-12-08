import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed5
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨5,0x80000500000a00001400002,0⟩
private def b1 : PackedBoard := ⟨5,0x80000500000b00001400006,0⟩
private def b2 : PackedBoard := ⟨5,0x90000500000a00001400012,0⟩

private theorem x1 : Excluded 5 b1 := by
  apply mixed_mark_step 5 b1 ⟨0,by decide⟩ [[4,3,2,1]] (by decide +kernel)
  apply mixed_mark_step 5 (b1.confirmTwo 0) ⟨1,by decide⟩ [[4,3,2,0]] (by decide +kernel)
  apply mixed_mark_step 5 ((b1.confirmTwo 0).confirmTwo 1) ⟨4,by decide⟩ [[0,1,2,3]] (by decide +kernel)
  exact many_marks 5 (((b1.confirmTwo 0).confirmTwo 1).confirmTwo 4) (by decide +kernel)

private theorem x2 : Excluded 5 b2 := by
  apply mixed_mark_step 5 b2 ⟨0,by decide⟩ [[4,3,2,1]] (by decide +kernel)
  apply mixed_mark_step 5 (b2.confirmTwo 0) ⟨1,by decide⟩ [[0,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 5 ((b2.confirmTwo 0).confirmTwo 1) ⟨2,by decide⟩ [[1,0,4,3]] (by decide +kernel)
  apply mixed_mark_step 5 (((b2.confirmTwo 0).confirmTwo 1).confirmTwo 2) ⟨3,by decide⟩ [[4,0,1,2]] (by decide +kernel)
  apply mixed_mark_step 5 ((((b2.confirmTwo 0).confirmTwo 1).confirmTwo 2).confirmTwo 3) ⟨4,by decide⟩ [[0,1,2,3]] (by decide +kernel)
  exact many_marks 5 (((((b2.confirmTwo 0).confirmTwo 1).confirmTwo 2).confirmTwo 3).confirmTwo 4) (by decide +kernel)

private theorem x0 : Excluded 5 b0 := by
  apply split 5 b0 ⟨0,by decide⟩ [[4,3,2,1,0]] (by decide +kernel) [b1,b2] (by decide +kernel)
  exact ⟨x1,⟨x2,True.intro⟩⟩

theorem root_excluded : Excluded 5 (PackedBoard.pack (pathDiagram 5)) := by
  change Excluded 5 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed5
