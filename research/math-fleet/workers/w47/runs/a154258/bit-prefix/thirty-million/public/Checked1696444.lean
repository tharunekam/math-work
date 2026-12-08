module

public import Segment1696444Part00
public import Segment1696444Part04
public import Segment1696444Part08
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B1696444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1341).all (testPrime flags 1688488 107955) = true := by
  apply pages_sound
  change (List.range 11).all _ = true
  rw [show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, Bool.true_and]
theorem coverage : coverTest flags 7956 107955 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 1696444 1796443 := by
  intro n lo hi
  exact ⟨1688488,7956,107955,flags,1341,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B1696444
