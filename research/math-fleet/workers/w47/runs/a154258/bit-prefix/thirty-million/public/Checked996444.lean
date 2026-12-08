module

public import Segment996444Part00
public import Segment996444Part04
public import Segment996444Part08
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B996444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1048).all (testPrime flags 982472 113971) = true := by
  apply pages_sound
  change (List.range 9).all _ = true
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, Bool.true_and]
theorem coverage : coverTest flags 13972 113971 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 996444 1096443 := by
  intro n lo hi
  exact ⟨982472,13972,113971,flags,1048,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B996444
