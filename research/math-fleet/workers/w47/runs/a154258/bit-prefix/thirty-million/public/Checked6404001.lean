module

public import Segment6404001Part00
public import Segment6404001Part04
public import Segment6404001Part08
public import Segment6404001Part12
public import Segment6404001Part16
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B6404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 2551).all (testPrime flags 6357608 146392) = true := by
  apply pages_sound
  change (List.range 20).all _ = true
  rw [show List.range 20 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, Bool.true_and]
theorem coverage : coverTest flags 46393 146392 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 6404001 6504000 := by
  intro n lo hi
  exact ⟨6357608,46393,146392,flags,2551,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B6404001
