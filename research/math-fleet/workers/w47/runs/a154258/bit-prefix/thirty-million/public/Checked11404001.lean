module

public import Segment11404001Part00
public import Segment11404001Part01
public import Segment11404001Part02
public import Segment11404001Part03
public import Segment11404001Part04
public import Segment11404001Part05
public import Segment11404001Part06
public import Segment11404001Part07
public import Segment11404001Part08
public import Segment11404001Part09
public import Segment11404001Part10
public import Segment11404001Part11
public import Segment11404001Part12
public import Segment11404001Part13
public import Segment11404001Part14
public import Segment11404001Part15
public import Segment11404001Part16
public import Segment11404001Part17
public import Segment11404001Part18
public import Segment11404001Part19
public import Segment11404001Part20
public import Segment11404001Part21
public import Segment11404001Part22
public import Segment11404001Part23
public import Segment11404001Part24
public import Segment11404001Part25
public import Segment11404001Part26
public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover.B11404001
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem prime_bits : (divisorsBelow 3392).all (testPrime flags 11383248 120752) = true := by
  apply pages_sound
  change (List.range 27).all _ = true
  rw [show List.range 27 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] by decide +kernel]
  simp only [List.all_cons, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, Bool.true_and]
theorem coverage : coverTest flags 20753 120752 shifts = true := by decide +kernel
#print axioms prime_bits
#print axioms coverage
theorem covers_inputs : Covers 196443 11404001 11504000 := by
  intro n lo hi
  exact ⟨11383248,20753,120752,flags,3392,shifts,
    by decide +kernel, by decide +kernel, prime_bits, shifts_valid, coverage, lo, hi⟩
#print axioms covers_inputs
end A154258.SegmentedPrimeCover.B11404001
