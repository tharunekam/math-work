import PackedWitness
namespace MathFleet.W104.OddFibres.N36P1R0
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 300000
def inputs : List Nat := [47221876360, 47221876361, 5208398639, 5208398638, 67346396167, 67346396166, 12479975619, 12479975618]
def inverse : Nat → Nat
  | 1 => 1
  | 16402648044 => 52635355888
  | 16402648045 => 68392198019
  | 22826242702 => 45272588974
  | 22826242703 => 25881291732
  | 34787161674 => 65495156995
  | 34787161675 => 48050866291
  | 50614074790 => 37143262926
  | 50614074791 => 52500962670
  | 57075377348 => 42356718736
  | 57075377349 => 16019149527
  | 62685556520 => 54780068447
  | 62685556521 => 9932646945
  | _ => 0
theorem model : packedPow 36 8946462165 2 37 68719476736 = 2 := by decide +kernel
theorem original_row : rowCheck 36 8946462165 36 34351218656 4614014440 inputs inverse = true := by decide +kernel
#print axioms model
#print axioms original_row
end MathFleet.W104.OddFibres.N36P1R0
