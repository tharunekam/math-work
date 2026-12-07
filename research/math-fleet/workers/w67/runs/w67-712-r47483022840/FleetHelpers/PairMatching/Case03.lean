prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case03
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 158204, 104002, 104002, 104034, 104018, 103998, 259586, 259586, 158204, 158204, 235010, 158204, 251778, 243586, 158204, 158204, 130946]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [158204, 0, 158137, 158133, 158093, 158093, 158081, 104061, 104061, 162176, 162176, 104061, 257920, 104061, 104061, 227712, 194944, 104061]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [104002, 158137, 0, 99906, 99938, 99922, 27065, 259650, 259650, 162233, 162233, 235074, 257921, 251842, 243650, 162233, 162233, 130946]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [104002, 158133, 99906, 0, 99938, 99922, 27061, 259650, 259650, 162229, 162229, 235074, 257921, 251842, 243650, 162229, 162229, 130946]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [104034, 158093, 99938, 99938, 0, 2445, 27021, 259682, 259682, 162189, 162189, 235106, 257921, 251842, 243650, 227725, 194957, 130946]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [104018, 158093, 99922, 99922, 2445, 0, 27021, 259666, 259666, 162189, 162189, 235090, 257921, 251842, 243650, 227725, 194957, 130946]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [103998, 158081, 27065, 27061, 27021, 27021, 0, 235070, 235070, 162177, 162177, 235070, 257921, 235070, 235070, 227713, 194945, 130946]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [259586, 104061, 259650, 259650, 259682, 259666, 235070, 0, 258048, 101503, 100991, 259584, 2431, 2365, 2365, 3967, 3967, 2429]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [259586, 104061, 259650, 259650, 259682, 259666, 235070, 258048, 0, 101503, 100991, 259584, 2303, 2237, 2237, 3839, 3839, 2301]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [158204, 162176, 162233, 162229, 162189, 162189, 162177, 101503, 101503, 0, 160128, 25087, 99454, 101503, 101503, 225664, 192896, 99455]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [158204, 162176, 162233, 162229, 162189, 162189, 162177, 100991, 100991, 160128, 0, 25087, 98942, 100991, 100991, 225664, 192896, 98943]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [235010, 104061, 235074, 235074, 235106, 235090, 235070, 259584, 259584, 25087, 25087, 0, 25087, 251776, 243584, 25087, 25087, 25085]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [158204, 257920, 257921, 257921, 257921, 257921, 257921, 2431, 2303, 99454, 98942, 25087, 0, 2175, 2175, 1662, 1662, 127]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [251778, 104061, 251842, 251842, 251842, 251842, 235070, 2365, 2237, 101503, 100991, 251776, 2175, 0, 2109, 3711, 3711, 2173]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [243586, 104061, 243650, 243650, 243650, 243650, 235070, 2365, 2237, 101503, 100991, 243584, 2175, 2109, 0, 3711, 3711, 2173]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [158204, 227712, 162233, 162229, 227725, 227725, 227713, 3967, 3839, 225664, 225664, 25087, 1662, 3711, 3711, 0, 1650, 1663]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [158204, 194944, 162233, 162229, 194957, 194957, 194945, 3967, 3839, 192896, 192896, 25087, 1662, 3711, 3711, 1650, 0, 1663]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [130946, 104061, 130946, 130946, 130946, 130946, 130946, 2429, 2301, 99455, 98943, 25085, 127, 2173, 2173, 1663, 1663, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case03
#print axioms FleetHelpers.PairMatching.Case03.allRegular
#print axioms FleetHelpers.PairMatching.Case03.matching
