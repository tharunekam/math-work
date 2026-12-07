prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case01
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 12284, 12282, 104950, 104942, 119262, 250174, 250174, 7934, 250118, 250118, 250142, 12280, 249862, 12000, 12024, 12024, 11968]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [12284, 0, 249857, 259585, 259585, 261633, 261761, 261697, 258049, 158969, 158457, 255713, 508, 135161, 4092, 2556, 2556, 12284]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [12282, 249857, 0, 259585, 259585, 261633, 261761, 261697, 258049, 158969, 158457, 255713, 506, 135161, 4090, 2554, 2554, 12282]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [104950, 259585, 259585, 0, 157185, 159233, 159361, 159297, 255489, 104950, 104950, 157409, 255495, 104950, 104950, 227079, 194311, 104950]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [104942, 259585, 259585, 157185, 0, 159233, 159361, 159297, 255489, 104942, 104942, 157409, 255495, 104942, 104942, 227079, 194311, 104942]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [119262, 261633, 261633, 159233, 159233, 0, 142977, 142913, 257537, 102878, 102878, 4574, 257543, 119262, 241951, 227079, 194311, 119262]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [250174, 261761, 261761, 159361, 159361, 142977, 0, 318, 257665, 102718, 102718, 4414, 257543, 119102, 241951, 227079, 194311, 119103]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [250174, 261697, 261697, 159297, 159297, 142913, 318, 0, 257601, 102718, 102718, 4414, 257543, 119102, 241951, 227079, 194311, 119103]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [7934, 258049, 258049, 255489, 255489, 257537, 257665, 257601, 0, 158969, 158457, 255713, 253959, 7934, 7934, 6398, 6398, 7934]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [250118, 158969, 158969, 104950, 104942, 102878, 102718, 102718, 158969, 0, 102662, 102686, 158969, 119046, 241927, 158969, 158969, 119047]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [250118, 158457, 158457, 104950, 104942, 102878, 102718, 102718, 158457, 102662, 0, 102686, 158457, 119046, 241927, 158457, 158457, 119047]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [250142, 255713, 255713, 157409, 157409, 4574, 4414, 4414, 255713, 102686, 102686, 0, 255713, 119070, 241951, 227079, 194311, 119071]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [12280, 508, 506, 255495, 255495, 257543, 257543, 257543, 253959, 158969, 158457, 255713, 0, 135161, 4088, 2552, 2552, 12280]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [249862, 135161, 135161, 104950, 104942, 119262, 119102, 119102, 7934, 119046, 119046, 119070, 135161, 0, 134881, 134905, 134905, 118791]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [12000, 4092, 4090, 104950, 104942, 241951, 241951, 241951, 7934, 241927, 241927, 241951, 4088, 134881, 0, 3832, 3832, 12000]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [12024, 2556, 2554, 227079, 227079, 227079, 227079, 227079, 6398, 158969, 158457, 227079, 2552, 134905, 3832, 0, 2296, 12024]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [12024, 2556, 2554, 194311, 194311, 194311, 194311, 194311, 6398, 158969, 158457, 194311, 2552, 134905, 3832, 2296, 0, 12024]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [11968, 12284, 12282, 104950, 104942, 119262, 119103, 119103, 7934, 119047, 119047, 119071, 12280, 118791, 12000, 12024, 12024, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,6) (3,4) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case01
#print axioms FleetHelpers.PairMatching.Case01.allRegular
#print axioms FleetHelpers.PairMatching.Case01.matching
