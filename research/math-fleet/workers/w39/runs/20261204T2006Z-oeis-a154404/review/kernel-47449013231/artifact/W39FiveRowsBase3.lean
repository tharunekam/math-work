import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk30 : PartialRowCover.Segment B R₀ holes 3780 126 := by decide

theorem baseChunk31 : PartialRowCover.Segment B R₀ holes 3906 126 := by decide

theorem baseChunk32 : PartialRowCover.Segment B R₀ holes 4032 126 := by decide

theorem baseChunk33 : PartialRowCover.Segment B R₀ holes 4158 126 := by decide

theorem baseChunk34 : PartialRowCover.Segment B R₀ holes 4284 126 := by decide

theorem baseChunk35 : PartialRowCover.Segment B R₀ holes 4410 126 := by decide

theorem baseChunk36 : PartialRowCover.Segment B R₀ holes 4536 126 := by decide

theorem baseChunk37 : PartialRowCover.Segment B R₀ holes 4662 126 := by decide

theorem baseChunk38 : PartialRowCover.Segment B R₀ holes 4788 126 := by decide

theorem baseChunk39 : PartialRowCover.Segment B R₀ holes 4914 126 := by decide

theorem baseBatch3 : PartialRowCover.Segment B R₀ holes 3780 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk30 baseChunk31) (PartialRowCover.Segment.append baseChunk32 (PartialRowCover.Segment.append baseChunk33 baseChunk34))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk35 baseChunk36) (PartialRowCover.Segment.append baseChunk37 (PartialRowCover.Segment.append baseChunk38 baseChunk39))))

end W39FiveRows
