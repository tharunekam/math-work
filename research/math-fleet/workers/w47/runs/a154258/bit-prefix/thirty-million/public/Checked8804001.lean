module

public import Segment8804001Part00
public import Segment8804001Part04
public import Segment8804001Part08
public import Segment8804001Part12
public import Segment8804001Part16
public import Segment8804001Part20
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B8804001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 2984).all (testPrime flags 8775328 128672) = true := by
  apply pages_sound
  change (List.range 24).all _ = true
  rw [show List.range 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, Bool.true_and]
theorem coverage : coverTest flags 28673 128672 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 8804001 8904000 := by
  intro n lo hi
  exact ⟨8775328,28673,128672,flags,2984,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B8804001
