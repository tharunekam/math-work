import PackedWitness
namespace MathFleet.W104.OddFibres.N24P0R0
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 300000
def inputs : List Nat := [10180724, 10180725, 3424399, 3424398, 7667177, 7667176, 9426200, 9426201]
def inverse : Nat → Nat
  | 1 => 1
  | 1346924 => 6663967
  | 1346925 => 12734868
  | 4242790 => 15918173
  | 4242791 => 11410281
  | 11475194 => 13698388
  | 11475195 => 8663726
  | 12293526 => 990009
  | 12293527 => 569491
  | 15705500 => 15780945
  | 15705501 => 11351188
  | 16460016 => 15991437
  | 16460017 => 2604327
  | _ => 0
theorem model : packedPow 24 6881965 2 25 16777216 = 2 := by decide +kernel
theorem original_row : rowCheck 24 6881965 24 8353784 7176031 inputs inverse = true := by decide +kernel
#print axioms model
#print axioms original_row
end MathFleet.W104.OddFibres.N24P0R0
