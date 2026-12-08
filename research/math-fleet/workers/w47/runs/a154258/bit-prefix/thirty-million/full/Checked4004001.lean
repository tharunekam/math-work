import Segment4004001Part00
import Segment4004001Part04
import Segment4004001Part08
import Segment4004001Part12
namespace A154258.SegmentedPrimeCover.B4004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 2026).all (testPrime flags 3985128 118872) = true := by
  apply pages_sound
  change (List.range 16).all _ = true
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, Bool.true_and]
theorem coverage : coverTest flags 18873 118872 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
end A154258.SegmentedPrimeCover.B4004001
