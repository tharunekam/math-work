prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case05
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 80380, 260802, 260802, 260802, 260802, 73150, 73086, 260802, 50492, 260800, 5630, 3582, 1342, 1852, 1852, 1534, 1340]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [80380, 0, 182073, 182069, 181805, 181789, 189953, 189953, 181773, 80380, 80380, 255489, 255489, 253633, 80380, 80380, 196097, 80380]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [260802, 182073, 0, 71874, 72130, 72130, 190265, 190265, 71922, 211139, 80066, 190265, 190265, 253633, 243907, 227523, 190265, 129731]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [260802, 182069, 71874, 0, 72130, 72130, 190261, 190261, 71922, 211139, 80066, 190261, 190261, 253633, 243907, 227523, 190261, 129731]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [260802, 181805, 72130, 72130, 0, 6594, 189997, 189997, 50732, 211395, 80322, 255533, 255533, 253633, 244163, 227779, 196109, 129731]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [260802, 181789, 72130, 72130, 6594, 0, 189981, 189981, 50716, 211395, 80322, 255517, 255517, 253633, 244163, 227779, 196109, 129731]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [73150, 189953, 190265, 190261, 189997, 189981, 0, 188929, 189965, 73150, 181055, 254465, 254465, 72126, 73150, 73150, 195073, 73150]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [73086, 189953, 190265, 190261, 189997, 189981, 188929, 0, 189965, 73086, 181055, 254465, 254465, 72062, 73086, 73086, 195073, 73086]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [260802, 181773, 71922, 71922, 50732, 50716, 189965, 189965, 0, 211187, 80114, 255501, 255501, 253633, 211187, 211187, 196109, 129731]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [50492, 80380, 211139, 211139, 211395, 211395, 73150, 73086, 211187, 0, 211137, 50686, 50686, 50494, 243713, 227329, 50686, 50492]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [260800, 80380, 80066, 80066, 80322, 80322, 181055, 181055, 80114, 211137, 0, 181055, 181055, 181055, 243905, 227521, 181055, 129729]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [5630, 255489, 190265, 190261, 255533, 255517, 254465, 254465, 255501, 50686, 181055, 0, 253953, 4606, 6142, 6142, 4594, 5630]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [3582, 255489, 190265, 190261, 255533, 255517, 254465, 254465, 255501, 50686, 181055, 253953, 0, 2558, 4094, 4094, 2546, 3582]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [1342, 253633, 253633, 253633, 253633, 253633, 72126, 72062, 253633, 50494, 181055, 4606, 2558, 0, 1854, 1854, 510, 1342]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [1852, 80380, 243907, 243907, 244163, 244163, 73150, 73086, 211187, 243713, 243905, 6142, 4094, 1854, 0, 1596, 2046, 1852]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [1852, 80380, 227523, 227523, 227779, 227779, 73150, 73086, 211187, 227329, 227521, 6142, 4094, 1854, 1596, 0, 2046, 1852]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [1534, 196097, 190265, 190261, 196109, 196109, 195073, 195073, 196109, 50686, 181055, 4594, 2546, 510, 2046, 2046, 0, 1534]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [1340, 80380, 129731, 129731, 129731, 129731, 73150, 73086, 129731, 50492, 129729, 5630, 3582, 1342, 1852, 1852, 1534, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case05
#print axioms FleetHelpers.PairMatching.Case05.allRegular
#print axioms FleetHelpers.PairMatching.Case05.matching
