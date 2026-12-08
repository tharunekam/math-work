module

public import Segment13704001Part00
public import Segment13704001Part04
public import Segment13704001Part08
public import Segment13704001Part12
public import Segment13704001Part16
public import Segment13704001Part20
public import Segment13704001Part24
public import Segment13704001Part28
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B13704001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 3716).all (testPrime flags 13649688 154312) = true := by
  apply pages_sound
  change (List.range 30).all _ = true
  rw [show List.range 30 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, Bool.true_and]
theorem coverage : coverTest flags 54313 154312 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 13704001 13804000 := by
  intro n lo hi
  exact ⟨13649688,54313,154312,flags,3716,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B13704001
