import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk10 : PartialRowCover.Segment B R₀ holes 1260 126 := by decide

theorem baseChunk11 : PartialRowCover.Segment B R₀ holes 1386 126 := by decide

theorem baseChunk12 : PartialRowCover.Segment B R₀ holes 1512 126 := by decide

theorem baseChunk13 : PartialRowCover.Segment B R₀ holes 1638 126 := by decide

theorem baseChunk14 : PartialRowCover.Segment B R₀ holes 1764 126 := by decide

theorem baseChunk15 : PartialRowCover.Segment B R₀ holes 1890 126 := by decide

theorem baseChunk16 : PartialRowCover.Segment B R₀ holes 2016 126 := by decide

theorem baseChunk17 : PartialRowCover.Segment B R₀ holes 2142 126 := by decide

theorem baseChunk18 : PartialRowCover.Segment B R₀ holes 2268 126 := by decide

theorem baseChunk19 : PartialRowCover.Segment B R₀ holes 2394 126 := by decide

theorem baseBatch1 : PartialRowCover.Segment B R₀ holes 1260 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk10 baseChunk11) (PartialRowCover.Segment.append baseChunk12 (PartialRowCover.Segment.append baseChunk13 baseChunk14))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk15 baseChunk16) (PartialRowCover.Segment.append baseChunk17 (PartialRowCover.Segment.append baseChunk18 baseChunk19))))

end W39FiveRows
