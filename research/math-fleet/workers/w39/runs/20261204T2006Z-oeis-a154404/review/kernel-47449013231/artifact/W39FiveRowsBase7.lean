import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk70 : PartialRowCover.Segment B R₀ holes 8820 126 := by decide

theorem baseChunk71 : PartialRowCover.Segment B R₀ holes 8946 126 := by decide

theorem baseChunk72 : PartialRowCover.Segment B R₀ holes 9072 126 := by decide

theorem baseChunk73 : PartialRowCover.Segment B R₀ holes 9198 126 := by decide

theorem baseChunk74 : PartialRowCover.Segment B R₀ holes 9324 126 := by decide

theorem baseChunk75 : PartialRowCover.Segment B R₀ holes 9450 126 := by decide

theorem baseChunk76 : PartialRowCover.Segment B R₀ holes 9576 126 := by decide

theorem baseChunk77 : PartialRowCover.Segment B R₀ holes 9702 126 := by decide

theorem baseChunk78 : PartialRowCover.Segment B R₀ holes 9828 126 := by decide

theorem baseChunk79 : PartialRowCover.Segment B R₀ holes 9954 126 := by decide

theorem baseBatch7 : PartialRowCover.Segment B R₀ holes 8820 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk70 baseChunk71) (PartialRowCover.Segment.append baseChunk72 (PartialRowCover.Segment.append baseChunk73 baseChunk74))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk75 baseChunk76) (PartialRowCover.Segment.append baseChunk77 (PartialRowCover.Segment.append baseChunk78 baseChunk79))))

end W39FiveRows
