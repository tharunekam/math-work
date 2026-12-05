import PackedWitness
namespace MathFleet.W104.OddFibres.N36P1R1
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 300000
def inputs : List Nat := [47247428689, 47247428688, 41154603239, 41154603238, 6014959388, 6014959389, 15538772672, 15538772673]
def inverse : Nat → Nat
  | 1 => 1
  | 11092616374 => 55469848996
  | 11092616375 => 29467346119
  | 12761834972 => 49505637138
  | 12761834973 => 63829687861
  | 37010822800 => 43601994438
  | 37010822801 => 21746986562
  | 38445357050 => 16629373797
  | 38445357051 => 24632821778
  | 43137348134 => 35578774159
  | 43137348135 => 15980873875
  | 44672381772 => 4662203839
  | 44672381773 => 1935870854
  | _ => 0
theorem model : packedPow 36 8946462165 2 37 68719476736 = 2 := by decide +kernel
theorem original_row : rowCheck 36 8946462165 36 33822734336 4615193296 inputs inverse = true := by decide +kernel
#print axioms model
#print axioms original_row
end MathFleet.W104.OddFibres.N36P1R1
