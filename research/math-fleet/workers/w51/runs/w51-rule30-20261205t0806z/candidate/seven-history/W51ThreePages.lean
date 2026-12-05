import W51ThreeBank0
import W51ThreeBank1
import W51ThreeBank2
import W51ThreeBank3
import W51ThreeBank4
import W51ThreeBank5
import W51ThreeBank6
import W51ThreeBank7
import W51ThreeCalibration
import W51ThreeLower

/-! All 64 checked pages cover the complete set of nonforcing fourteen-bit
histories. Each word has two physically realized, distinct eastern triples. -/

namespace W51.ThreePages

open W51.ThreeWitness W51.ThreePhysical W51.Word13

theorem all_pages (k : Nat) (hk : k<64) : Page k := by
  match k with
  | 0 => exact W51.ThreeWitness.Calibration.first
  | 1 => exact W51.ThreeWitness.Bank0.page1
  | 2 => exact W51.ThreeWitness.Bank0.page2
  | 3 => exact W51.ThreeWitness.Bank0.page3
  | 4 => exact W51.ThreeWitness.Bank0.page4
  | 5 => exact W51.ThreeWitness.Bank0.page5
  | 6 => exact W51.ThreeWitness.Bank0.page6
  | 7 => exact W51.ThreeWitness.Bank0.page7
  | 8 => exact W51.ThreeWitness.Bank1.page8
  | 9 => exact W51.ThreeWitness.Bank1.page9
  | 10 => exact W51.ThreeWitness.Bank1.page10
  | 11 => exact W51.ThreeWitness.Bank1.page11
  | 12 => exact W51.ThreeWitness.Bank1.page12
  | 13 => exact W51.ThreeWitness.Bank1.page13
  | 14 => exact W51.ThreeWitness.Bank1.page14
  | 15 => exact W51.ThreeWitness.Bank1.page15
  | 16 => exact W51.ThreeWitness.Bank2.page16
  | 17 => exact W51.ThreeWitness.Bank2.page17
  | 18 => exact W51.ThreeWitness.Bank2.page18
  | 19 => exact W51.ThreeWitness.Bank2.page19
  | 20 => exact W51.ThreeWitness.Bank2.page20
  | 21 => exact W51.ThreeWitness.Bank2.page21
  | 22 => exact W51.ThreeWitness.Bank2.page22
  | 23 => exact W51.ThreeWitness.Bank2.page23
  | 24 => exact W51.ThreeWitness.Bank3.page24
  | 25 => exact W51.ThreeWitness.Bank3.page25
  | 26 => exact W51.ThreeWitness.Bank3.page26
  | 27 => exact W51.ThreeWitness.Bank3.page27
  | 28 => exact W51.ThreeWitness.Bank3.page28
  | 29 => exact W51.ThreeWitness.Bank3.page29
  | 30 => exact W51.ThreeWitness.Bank3.page30
  | 31 => exact W51.ThreeWitness.Bank3.page31
  | 32 => exact W51.ThreeWitness.Calibration.middle
  | 33 => exact W51.ThreeWitness.Bank4.page33
  | 34 => exact W51.ThreeWitness.Bank4.page34
  | 35 => exact W51.ThreeWitness.Bank4.page35
  | 36 => exact W51.ThreeWitness.Bank4.page36
  | 37 => exact W51.ThreeWitness.Bank4.page37
  | 38 => exact W51.ThreeWitness.Bank4.page38
  | 39 => exact W51.ThreeWitness.Bank4.page39
  | 40 => exact W51.ThreeWitness.Bank5.page40
  | 41 => exact W51.ThreeWitness.Bank5.page41
  | 42 => exact W51.ThreeWitness.Bank5.page42
  | 43 => exact W51.ThreeWitness.Bank5.page43
  | 44 => exact W51.ThreeWitness.Bank5.page44
  | 45 => exact W51.ThreeWitness.Bank5.page45
  | 46 => exact W51.ThreeWitness.Bank5.page46
  | 47 => exact W51.ThreeWitness.Bank5.page47
  | 48 => exact W51.ThreeWitness.Bank6.page48
  | 49 => exact W51.ThreeWitness.Bank6.page49
  | 50 => exact W51.ThreeWitness.Bank6.page50
  | 51 => exact W51.ThreeWitness.Bank6.page51
  | 52 => exact W51.ThreeWitness.Bank6.page52
  | 53 => exact W51.ThreeWitness.Bank6.page53
  | 54 => exact W51.ThreeWitness.Bank6.page54
  | 55 => exact W51.ThreeWitness.Bank6.page55
  | 56 => exact W51.ThreeWitness.Bank7.page56
  | 57 => exact W51.ThreeWitness.Bank7.page57
  | 58 => exact W51.ThreeWitness.Bank7.page58
  | 59 => exact W51.ThreeWitness.Bank7.page59
  | 60 => exact W51.ThreeWitness.Bank7.page60
  | 61 => exact W51.ThreeWitness.Bank7.page61
  | 62 => exact W51.ThreeWitness.Bank7.page62
  | 63 => exact W51.ThreeWitness.Calibration.last
  | n+64 => omega

theorem complete (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (T : Nat) (hT : 3934≤T) : CompleteAt s T :=
  coverage s start update all_pages T hT

#print axioms all_pages
#print axioms complete
end W51.ThreePages
