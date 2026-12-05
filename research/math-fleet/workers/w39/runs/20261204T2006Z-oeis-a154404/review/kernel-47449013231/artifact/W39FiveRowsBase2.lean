import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk20 : PartialRowCover.Segment B R₀ holes 2520 126 := by decide

theorem baseChunk21 : PartialRowCover.Segment B R₀ holes 2646 126 := by decide

theorem baseChunk22 : PartialRowCover.Segment B R₀ holes 2772 126 := by decide

theorem baseChunk23 : PartialRowCover.Segment B R₀ holes 2898 126 := by decide

theorem baseChunk24 : PartialRowCover.Segment B R₀ holes 3024 126 := by decide

theorem baseChunk25 : PartialRowCover.Segment B R₀ holes 3150 126 := by decide

theorem baseChunk26 : PartialRowCover.Segment B R₀ holes 3276 126 := by decide

theorem baseChunk27 : PartialRowCover.Segment B R₀ holes 3402 126 := by decide

theorem baseChunk28 : PartialRowCover.Segment B R₀ holes 3528 126 := by decide

theorem baseChunk29 : PartialRowCover.Segment B R₀ holes 3654 126 := by decide

theorem baseBatch2 : PartialRowCover.Segment B R₀ holes 2520 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk20 baseChunk21) (PartialRowCover.Segment.append baseChunk22 (PartialRowCover.Segment.append baseChunk23 baseChunk24))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk25 baseChunk26) (PartialRowCover.Segment.append baseChunk27 (PartialRowCover.Segment.append baseChunk28 baseChunk29))))

end W39FiveRows
