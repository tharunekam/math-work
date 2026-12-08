module

public import Segment2096444Part00
public import Segment2096444Part04
public import Segment2096444Part08
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B2096444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1483).all (testPrime flags 2085328 111115) = true := by
  apply pages_sound
  change (List.range 12).all _ = true
  rw [show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, Bool.true_and]
theorem coverage : coverTest flags 11116 111115 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 2096444 2196443 := by
  intro n lo hi
  exact ⟨2085328,11116,111115,flags,1483,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B2096444
