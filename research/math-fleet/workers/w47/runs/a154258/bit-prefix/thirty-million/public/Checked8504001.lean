module

public import Segment8504001Part00
public import Segment8504001Part04
public import Segment8504001Part08
public import Segment8504001Part12
public import Segment8504001Part16
public import Segment8504001Part20
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B8504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 2934).all (testPrime flags 8486280 117720) = true := by
  apply pages_sound
  change (List.range 23).all _ = true
  rw [show List.range 23 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, Bool.true_and]
theorem coverage : coverTest flags 17721 117720 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 8504001 8604000 := by
  intro n lo hi
  exact ⟨8486280,17721,117720,flags,2934,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B8504001
