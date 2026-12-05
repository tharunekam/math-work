import PackedWitness
namespace MathFleet.W104.OddFibres.N24P0R1
open MathFleet.W23.A401119 MathFleet.W104.PackedWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 300000
def inputs : List Nat := [7096360, 7096361, 902716, 902717, 67939, 67938, 16236375, 16236374]
def inverse : Nat → Nat
  | 1 => 1
  | 839518 => 11688142
  | 839519 => 16727270
  | 6393364 => 12084433
  | 6393365 => 5134800
  | 7160138 => 10864957
  | 7160139 => 10876165
  | 10221438 => 4025802
  | 10221439 => 8297950
  | 16168500 => 12420496
  | 16168501 => 4849840
  | 16415082 => 15941587
  | 16415083 => 5396611
  | _ => 0
theorem model : packedPow 24 6881965 2 25 16777216 = 2 := by decide +kernel
theorem original_row : rowCheck 24 6881965 24 7862144 7176030 inputs inverse = true := by decide +kernel
#print axioms model
#print axioms original_row
end MathFleet.W104.OddFibres.N24P0R1
