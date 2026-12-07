prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case15
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 252, 261890, 261890, 261890, 261890, 261890, 261890, 116476, 116220, 115708, 12540, 10492, 6396, 2044, 2044, 2044, 252]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [252, 0, 261889, 261889, 261889, 261889, 261889, 261889, 116476, 116220, 115708, 12540, 10492, 6396, 2044, 2044, 2044, 252]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [261890, 261889, 0, 116480, 116480, 116672, 116640, 116576, 145659, 145659, 145659, 247555, 247555, 247555, 145659, 145659, 145659, 130819]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [261890, 261889, 116480, 0, 116480, 116672, 116640, 116576, 145655, 145655, 145655, 247555, 247555, 247555, 145655, 145655, 145655, 130819]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [261890, 261889, 116480, 116480, 0, 116672, 116640, 116576, 145647, 145647, 145647, 247555, 247555, 247555, 145647, 145647, 145647, 130819]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [261890, 261889, 116672, 116672, 116672, 0, 14364, 14364, 145439, 145439, 145439, 247747, 247747, 247747, 243743, 227359, 194591, 130819]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [261890, 261889, 116640, 116640, 116640, 14364, 0, 14364, 145439, 145439, 145439, 247715, 247715, 247715, 243743, 227359, 194591, 130819]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [261890, 261889, 116576, 116576, 116576, 14364, 14364, 0, 145439, 145439, 145439, 247651, 247651, 247651, 243743, 227359, 194591, 130819]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [116476, 116476, 145659, 145655, 145647, 145439, 145439, 145439, 0, 145411, 145411, 116476, 116476, 116476, 243715, 227331, 194563, 116476]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [116220, 116220, 145659, 145655, 145647, 145439, 145439, 145439, 145411, 0, 145411, 116220, 116220, 116220, 243715, 227331, 194563, 116220]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [115708, 115708, 145659, 145655, 145647, 145439, 145439, 145439, 145411, 145411, 0, 115708, 115708, 115708, 243715, 227331, 194563, 115708]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [12540, 12540, 247555, 247555, 247555, 247747, 247715, 247651, 116476, 116220, 115708, 0, 245763, 245763, 14332, 14332, 14332, 12540]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [10492, 10492, 247555, 247555, 247555, 247747, 247715, 247651, 116476, 116220, 115708, 245763, 0, 245763, 12284, 12284, 12284, 10492]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [6396, 6396, 247555, 247555, 247555, 247747, 247715, 247651, 116476, 116220, 115708, 245763, 245763, 0, 8188, 8188, 8188, 6396]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [2044, 2044, 145659, 145655, 145647, 243743, 243743, 243743, 243715, 243715, 243715, 14332, 12284, 8188, 0, 2016, 2016, 2044]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [2044, 2044, 145659, 145655, 145647, 227359, 227359, 227359, 227331, 227331, 227331, 14332, 12284, 8188, 2016, 0, 2016, 2044]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [2044, 2044, 145659, 145655, 145647, 194591, 194591, 194591, 194563, 194563, 194563, 14332, 12284, 8188, 2016, 2016, 0, 2044]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [252, 252, 130819, 130819, 130819, 130819, 130819, 130819, 116476, 116220, 115708, 12540, 10492, 6396, 2044, 2044, 2044, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case15
#print axioms FleetHelpers.PairMatching.Case15.allRegular
#print axioms FleetHelpers.PairMatching.Case15.matching
