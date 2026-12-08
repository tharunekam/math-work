module

public import Segment5104001Part00
public import Segment5104001Part04
public import Segment5104001Part08
public import Segment5104001Part12
public import Segment5104001Part16
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B5104001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 2282).all (testPrime flags 5086280 117720) = true := by
  apply pages_sound
  change (List.range 18).all _ = true
  rw [show List.range 18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, Bool.true_and]
theorem coverage : coverTest flags 17721 117720 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 5104001 5204000 := by
  intro n lo hi
  exact ⟨5086280,17721,117720,flags,2282,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B5104001
