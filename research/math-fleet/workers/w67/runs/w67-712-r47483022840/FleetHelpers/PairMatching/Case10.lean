prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case10
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 64512, 64512, 64512, 65504, 65488, 65456, 65392, 65264, 97776, 197630, 197630, 197630, 197630, 197630, 197118, 65024, 64512]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [64512, 0, 64512, 64512, 65504, 65488, 65456, 65392, 65264, 97776, 197629, 197629, 197629, 197629, 197629, 197117, 65024, 64512]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [64512, 64512, 0, 64512, 65504, 65488, 65456, 65392, 65264, 97776, 197627, 197627, 197627, 197627, 197627, 197115, 65024, 64512]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [64512, 64512, 64512, 0, 65504, 65488, 65456, 65392, 65264, 97776, 197623, 197623, 197623, 197623, 197623, 197111, 65024, 64512]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [65504, 65504, 65504, 65504, 0, 196623, 196623, 196623, 196623, 229391, 260111, 259087, 257039, 252943, 244751, 163343, 32736, 65504]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [65488, 65488, 65488, 65488, 196623, 0, 196623, 196623, 196623, 229391, 260111, 259087, 257039, 252943, 244751, 163343, 32720, 65488]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [65456, 65456, 65456, 65456, 196623, 196623, 0, 196623, 196623, 229391, 260111, 259087, 257039, 252943, 244751, 163343, 32688, 65456]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [65392, 65392, 65392, 65392, 196623, 196623, 196623, 0, 196623, 229391, 260111, 259087, 257039, 252943, 244751, 163343, 32624, 65392]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [65264, 65264, 65264, 65264, 196623, 196623, 196623, 196623, 0, 229391, 260111, 259087, 257039, 252943, 244751, 163343, 32496, 65264]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [97776, 97776, 97776, 97776, 229391, 229391, 229391, 229391, 229391, 0, 194575, 193551, 191503, 187407, 179215, 97776, 164351, 97776]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [197630, 197629, 197627, 197623, 260111, 260111, 260111, 260111, 260111, 194575, 0, 1008, 1008, 1008, 1008, 66544, 164351, 66559]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [197630, 197629, 197627, 197623, 259087, 259087, 259087, 259087, 259087, 193551, 1008, 0, 1008, 1008, 1008, 66544, 164351, 66559]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [197630, 197629, 197627, 197623, 257039, 257039, 257039, 257039, 257039, 191503, 1008, 1008, 0, 1008, 1008, 66544, 164351, 66559]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [197630, 197629, 197627, 197623, 252943, 252943, 252943, 252943, 252943, 187407, 1008, 1008, 1008, 0, 1008, 66544, 164351, 66559]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [197630, 197629, 197627, 197623, 244751, 244751, 244751, 244751, 244751, 179215, 1008, 1008, 1008, 1008, 0, 66544, 164351, 66559]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [197118, 197117, 197115, 197111, 163343, 163343, 163343, 163343, 163343, 97776, 66544, 66544, 66544, 66544, 66544, 0, 163343, 66047]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [65024, 65024, 65024, 65024, 32736, 32720, 32688, 32624, 32496, 164351, 164351, 164351, 164351, 164351, 164351, 163343, 0, 65024]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [64512, 64512, 64512, 64512, 65504, 65488, 65456, 65392, 65264, 97776, 66559, 66559, 66559, 66559, 66559, 66047, 65024, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case10
#print axioms FleetHelpers.PairMatching.Case10.allRegular
#print axioms FleetHelpers.PairMatching.Case10.matching
