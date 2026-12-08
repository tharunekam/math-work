module

public import Segment896444Part00
public import Segment896444Part04
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B896444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 999).all (testPrime flags 889504 106939) = true := by
  apply pages_sound
  change (List.range 8).all _ = true
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, Bool.true_and]
theorem coverage : coverTest flags 6940 106939 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 896444 996443 := by
  intro n lo hi
  exact ⟨889504,6940,106939,flags,999,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B896444
