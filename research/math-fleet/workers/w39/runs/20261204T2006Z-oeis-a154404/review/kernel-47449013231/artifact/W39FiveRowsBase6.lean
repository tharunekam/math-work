import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk60 : PartialRowCover.Segment B R₀ holes 7560 126 := by decide

theorem baseChunk61 : PartialRowCover.Segment B R₀ holes 7686 126 := by decide

theorem baseChunk62 : PartialRowCover.Segment B R₀ holes 7812 126 := by decide

theorem baseChunk63 : PartialRowCover.Segment B R₀ holes 7938 126 := by decide

theorem baseChunk64 : PartialRowCover.Segment B R₀ holes 8064 126 := by decide

theorem baseChunk65 : PartialRowCover.Segment B R₀ holes 8190 126 := by decide

theorem baseChunk66 : PartialRowCover.Segment B R₀ holes 8316 126 := by decide

theorem baseChunk67 : PartialRowCover.Segment B R₀ holes 8442 126 := by decide

theorem baseChunk68 : PartialRowCover.Segment B R₀ holes 8568 126 := by decide

theorem baseChunk69 : PartialRowCover.Segment B R₀ holes 8694 126 := by decide

theorem baseBatch6 : PartialRowCover.Segment B R₀ holes 7560 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk60 baseChunk61) (PartialRowCover.Segment.append baseChunk62 (PartialRowCover.Segment.append baseChunk63 baseChunk64))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk65 baseChunk66) (PartialRowCover.Segment.append baseChunk67 (PartialRowCover.Segment.append baseChunk68 baseChunk69))))

end W39FiveRows
