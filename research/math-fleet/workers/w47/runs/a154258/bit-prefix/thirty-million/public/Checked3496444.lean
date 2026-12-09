module

public import Segment3496444Part00
public import Segment3496444Part02
public import Segment3496444Part04
public import Segment3496444Part06
public import Segment3496444Part08
public import Segment3496444Part10
public import Segment3496444Part12
public import Segment3496444Part14
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B3496444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1897).all (testPrime flags 3375040 221403) = true := by
  apply pages_sound
  change (List.range 15).all _ = true
  rw [show List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, Bool.true_and]
theorem coverage : coverTest flags 121404 221403 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 3496444 3596443 := by
  intro n lo hi
  exact ⟨3375040,121404,221403,flags,1897,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B3496444
