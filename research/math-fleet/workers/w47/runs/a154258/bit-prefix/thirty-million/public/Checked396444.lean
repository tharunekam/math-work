module

public import Segment396444Part00
public import Segment396444Part04
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B396444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 705).all (testPrime flags 390832 105611) = true := by
  apply pages_sound
  change (List.range 6).all _ = true
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, Bool.true_and]
theorem coverage : coverTest flags 5612 105611 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 396444 496443 := by
  intro n lo hi
  exact ⟨390832,5612,105611,flags,705,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B396444
