module

public import Segment2796444Part00
public import Segment2796444Part01
public import Segment2796444Part02
public import Segment2796444Part03
public import Segment2796444Part04
public import Segment2796444Part05
public import Segment2796444Part06
public import Segment2796444Part07
public import Segment2796444Part08
public import Segment2796444Part09
public import Segment2796444Part10
public import Segment2796444Part11
public import Segment2796444Part12
public import Segment2796444Part13
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B2796444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1702).all (testPrime flags 2788464 107979) = true := by
  apply pages_sound
  change (List.range 14).all _ = true
  rw [show List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, Bool.true_and]
theorem coverage : coverTest flags 7980 107979 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 2796444 2896443 := by
  intro n lo hi
  exact ⟨2788464,7980,107979,flags,1702,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B2796444
