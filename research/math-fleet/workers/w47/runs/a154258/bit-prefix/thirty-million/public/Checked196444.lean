module

public import Segment196444Part00
public import Segment196444Part04
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B196444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 545).all (testPrime flags 193400 103043) = true := by
  apply pages_sound
  change (List.range 5).all _ = true
  rw [show List.range 5 = [0, 1, 2, 3, 4] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, Bool.true_and]
theorem coverage : coverTest flags 3044 103043 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 196444 296443 := by
  intro n lo hi
  exact ⟨193400,3044,103043,flags,545,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B196444
