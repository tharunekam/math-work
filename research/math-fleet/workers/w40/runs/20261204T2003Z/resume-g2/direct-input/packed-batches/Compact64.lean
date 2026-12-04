import CompactModel
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
theorem W40CompactValidate.last64 : W40CompactValidate.range 64 14472 = true := by decide +kernel
#print axioms W40CompactValidate.last64
