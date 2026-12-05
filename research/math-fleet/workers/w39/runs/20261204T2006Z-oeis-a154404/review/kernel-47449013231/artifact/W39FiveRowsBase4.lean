import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk40 : PartialRowCover.Segment B R₀ holes 5040 126 := by decide

theorem baseChunk41 : PartialRowCover.Segment B R₀ holes 5166 126 := by decide

theorem baseChunk42 : PartialRowCover.Segment B R₀ holes 5292 126 := by decide

theorem baseChunk43 : PartialRowCover.Segment B R₀ holes 5418 126 := by decide

theorem baseChunk44 : PartialRowCover.Segment B R₀ holes 5544 126 := by decide

theorem baseChunk45 : PartialRowCover.Segment B R₀ holes 5670 126 := by decide

theorem baseChunk46 : PartialRowCover.Segment B R₀ holes 5796 126 := by decide

theorem baseChunk47 : PartialRowCover.Segment B R₀ holes 5922 126 := by decide

theorem baseChunk48 : PartialRowCover.Segment B R₀ holes 6048 126 := by decide

theorem baseChunk49 : PartialRowCover.Segment B R₀ holes 6174 126 := by decide

theorem baseBatch4 : PartialRowCover.Segment B R₀ holes 5040 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk40 baseChunk41) (PartialRowCover.Segment.append baseChunk42 (PartialRowCover.Segment.append baseChunk43 baseChunk44))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk45 baseChunk46) (PartialRowCover.Segment.append baseChunk47 (PartialRowCover.Segment.append baseChunk48 baseChunk49))))

end W39FiveRows
