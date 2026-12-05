import PackedWitness
namespace MathFleet.W104.DescentSeven
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness
set_option maxHeartbeats 50000000
set_option maxRecDepth 200000
def inputs : List Nat := [38427733757988, 38427733757989, 56918273943723, 56918273943722, 69627180342120, 69627180342121]
def inverse : Nat → Nat
  | 1 => 1
  | 13842782761922 => 41977049794486
  | 13842782761923 => 4699795353970
  | 18929901926542 => 16192245991023
  | 18929901926543 => 31369863945108
  | 32574914317132 => 63215402307108
  | 32574914317133 => 2591008389877
  | _ => 0
theorem model : packedPow 46 50420412151737 2 47 70368744177664 = 2 := by decide +kernel
theorem original_row : rowCheck 46 50420412151737 46 70368735789062 465879865898 inputs inverse = true := by decide +kernel
#print axioms model
#print axioms original_row
end MathFleet.W104.DescentSeven
