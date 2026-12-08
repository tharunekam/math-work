import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed3
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨3,0x200001400002,0⟩

private theorem x0 : Excluded 3 b0 := by
  apply mixed_mark_step 3 b0 ⟨0,by decide⟩ [[2,1]] (by decide +kernel)
  apply mixed_mark_step 3 (b0.confirmTwo 0) ⟨2,by decide⟩ [[0,1]] (by decide +kernel)
  apply mixed_edge_step 3 ((b0.confirmTwo 0).confirmTwo 2) (by decide) ⟨0,by decide⟩ ⟨2,by decide⟩ [[2,1]] (by decide +kernel) (by decide +kernel)
  exact adjacent_marks 3 (((b0.confirmTwo 0).confirmTwo 2).addOld 0 2) ⟨0,by decide⟩ ⟨2,by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem root_excluded : Excluded 3 (PackedBoard.pack (pathDiagram 3)) := by
  change Excluded 3 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed3
