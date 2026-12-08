import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed4
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨4,0x100000a00001400002,0⟩

private theorem x0 : Excluded 4 b0 := by
  apply mixed_mark_step 4 b0 ⟨0,by decide⟩ [[3,2,1]] (by decide +kernel)
  apply mixed_mark_step 4 (b0.confirmTwo 0) ⟨3,by decide⟩ [[0,1,2]] (by decide +kernel)
  apply mixed_edge_step 4 ((b0.confirmTwo 0).confirmTwo 3) (by decide) ⟨0,by decide⟩ ⟨2,by decide⟩ [[3,2,1]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 4 (((b0.confirmTwo 0).confirmTwo 3).addOld 0 2) ⟨1,by decide⟩ [[3,2,0]] (by decide +kernel)

theorem root_excluded : Excluded 4 (PackedBoard.pack (pathDiagram 4)) := by
  change Excluded 4 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed4
