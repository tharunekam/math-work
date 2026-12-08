module

public import Segment6504001Part00
public import Segment6504001Part04
public import Segment6504001Part08
public import Segment6504001Part12
public import Segment6504001Part16
public import Segment6504001Part20
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B6504001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 2570).all (testPrime flags 6483208 120792) = true := by
  apply pages_sound
  change (List.range 21).all _ = true
  rw [show List.range 21 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, Bool.true_and]
theorem coverage : coverTest flags 20793 120792 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 6504001 6604000 := by
  intro n lo hi
  exact ⟨6483208,20793,120792,flags,2570,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B6504001
