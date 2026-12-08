module

public import Segment12004001Part00
public import Segment12004001Part01
public import Segment12004001Part02
public import Segment12004001Part03
public import Segment12004001Part04
public import Segment12004001Part05
public import Segment12004001Part06
public import Segment12004001Part07
public import Segment12004001Part08
public import Segment12004001Part09
public import Segment12004001Part10
public import Segment12004001Part11
public import Segment12004001Part12
public import Segment12004001Part13
public import Segment12004001Part14
public import Segment12004001Part15
public import Segment12004001Part16
public import Segment12004001Part17
public import Segment12004001Part18
public import Segment12004001Part19
public import Segment12004001Part20
public import Segment12004001Part21
public import Segment12004001Part22
public import Segment12004001Part23
public import Segment12004001Part24
public import Segment12004001Part25
public import Segment12004001Part26
public import Segment12004001Part27
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B12004001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 3480).all (testPrime flags 11861488 242512) = true := by
  apply pages_sound
  change (List.range 28).all _ = true
  rw [show List.range 28 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, Bool.true_and]
theorem coverage : coverTest flags 142513 242512 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 12004001 12104000 := by
  intro n lo hi
  exact ⟨11861488,142513,242512,flags,3480,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B12004001
