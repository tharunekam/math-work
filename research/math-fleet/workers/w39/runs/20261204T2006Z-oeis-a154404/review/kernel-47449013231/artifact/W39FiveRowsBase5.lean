import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk50 : PartialRowCover.Segment B R₀ holes 6300 126 := by decide

theorem baseChunk51 : PartialRowCover.Segment B R₀ holes 6426 126 := by decide

theorem baseChunk52 : PartialRowCover.Segment B R₀ holes 6552 126 := by decide

theorem baseChunk53 : PartialRowCover.Segment B R₀ holes 6678 126 := by decide

theorem baseChunk54 : PartialRowCover.Segment B R₀ holes 6804 126 := by decide

theorem baseChunk55 : PartialRowCover.Segment B R₀ holes 6930 126 := by decide

theorem baseChunk56 : PartialRowCover.Segment B R₀ holes 7056 126 := by decide

theorem baseChunk57 : PartialRowCover.Segment B R₀ holes 7182 126 := by decide

theorem baseChunk58 : PartialRowCover.Segment B R₀ holes 7308 126 := by decide

theorem baseChunk59 : PartialRowCover.Segment B R₀ holes 7434 126 := by decide

theorem baseBatch5 : PartialRowCover.Segment B R₀ holes 6300 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk50 baseChunk51) (PartialRowCover.Segment.append baseChunk52 (PartialRowCover.Segment.append baseChunk53 baseChunk54))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk55 baseChunk56) (PartialRowCover.Segment.append baseChunk57 (PartialRowCover.Segment.append baseChunk58 baseChunk59))))

end W39FiveRows
