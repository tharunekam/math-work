module

public import Segment1596444Part00
public import Segment1596444Part04
public import Segment1596444Part08
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B1596444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1303).all (testPrime flags 1588376 108067) = true := by
  apply pages_sound
  change (List.range 11).all _ = true
  rw [show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, Bool.true_and]
theorem coverage : coverTest flags 8068 108067 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 1596444 1696443 := by
  intro n lo hi
  exact ⟨1588376,8068,108067,flags,1303,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B1596444
