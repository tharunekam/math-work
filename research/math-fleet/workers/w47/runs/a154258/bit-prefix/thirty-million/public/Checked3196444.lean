module

public import Segment3196444Part00
public import Segment3196444Part04
public import Segment3196444Part08
public import Segment3196444Part12
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B3196444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1816).all (testPrime flags 3175680 120763) = true := by
  apply pages_sound
  change (List.range 15).all _ = true
  rw [show List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, Bool.true_and]
theorem coverage : coverTest flags 20764 120763 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 3196444 3296443 := by
  intro n lo hi
  exact ⟨3175680,20764,120763,flags,1816,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B3196444
