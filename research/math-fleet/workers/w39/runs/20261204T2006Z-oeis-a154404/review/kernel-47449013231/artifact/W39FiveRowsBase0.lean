import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChunk0 : PartialRowCover.Segment B R₀ holes 0 126 := by decide

theorem baseChunk1 : PartialRowCover.Segment B R₀ holes 126 126 := by decide

theorem baseChunk2 : PartialRowCover.Segment B R₀ holes 252 126 := by decide

theorem baseChunk3 : PartialRowCover.Segment B R₀ holes 378 126 := by decide

theorem baseChunk4 : PartialRowCover.Segment B R₀ holes 504 126 := by decide

theorem baseChunk5 : PartialRowCover.Segment B R₀ holes 630 126 := by decide

theorem baseChunk6 : PartialRowCover.Segment B R₀ holes 756 126 := by decide

theorem baseChunk7 : PartialRowCover.Segment B R₀ holes 882 126 := by decide

theorem baseChunk8 : PartialRowCover.Segment B R₀ holes 1008 126 := by decide

theorem baseChunk9 : PartialRowCover.Segment B R₀ holes 1134 126 := by decide

theorem baseBatch0 : PartialRowCover.Segment B R₀ holes 0 1260 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk0 baseChunk1) (PartialRowCover.Segment.append baseChunk2 (PartialRowCover.Segment.append baseChunk3 baseChunk4))) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseChunk5 baseChunk6) (PartialRowCover.Segment.append baseChunk7 (PartialRowCover.Segment.append baseChunk8 baseChunk9))))

end W39FiveRows
