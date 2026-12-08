module

public import Segment696444Part00
public import Segment696444Part04
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B696444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 893).all (testPrime flags 685328 111115) = true := by
  apply pages_sound
  change (List.range 7).all _ = true
  rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, Bool.true_and]
theorem coverage : coverTest flags 11116 111115 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 696444 796443 := by
  intro n lo hi
  exact ⟨685328,11116,111115,flags,893,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B696444
