import W51PackedLaw

/-! Ordinary-kernel pilot for the moving-pair transition certificate.
Each equality checks a complete fifteen-bit block at one of the two
high delays. The general transfer is provided by PackedLaw.block_sound. -/

namespace W51.PackedLawCalibration
open W51.PackedLaw

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem nine_block : violation 19 0 9=0 := by decide +kernel

theorem eight_block : violation 28 0 8=0 := by decide +kernel

#print axioms nine_block
#print axioms eight_block
end W51.PackedLawCalibration
