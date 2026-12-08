module

public import Segment1796444Part00
public import Segment1796444Part04
public import Segment1796444Part08
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B1796444
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 1378).all (testPrime flags 1785056 111387) = true := by
  apply pages_sound
  change (List.range 11).all _ = true
  rw [show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, Bool.true_and]
theorem coverage : coverTest flags 11388 111387 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 1796444 1896443 := by
  intro n lo hi
  exact ⟨1785056,11388,111387,flags,1378,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B1796444
