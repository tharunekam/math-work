prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case12
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 6264, 6264, 255878, 255878, 255878, 255878, 32632, 32504, 32248, 31736, 255878, 255878, 8184, 8184, 71800, 39032, 6264]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [6264, 0, 6264, 255877, 255877, 255877, 255877, 32632, 32504, 32248, 31736, 255877, 255877, 8184, 8184, 71800, 39032, 6264]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [6264, 6264, 0, 255875, 255875, 255875, 255875, 32632, 32504, 32248, 31736, 255875, 255875, 8184, 8184, 71800, 39032, 6264]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [255878, 255877, 255875, 0, 26496, 26496, 26496, 235639, 235639, 235639, 235639, 30592, 28544, 235639, 235639, 157575, 157575, 124807]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [255878, 255877, 255875, 26496, 0, 26496, 26496, 235631, 235631, 235631, 235631, 30592, 28544, 235631, 235631, 157575, 157575, 124807]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [255878, 255877, 255875, 26496, 26496, 0, 26496, 235615, 235615, 235615, 235615, 30592, 28544, 235615, 235615, 157575, 157575, 124807]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [255878, 255877, 255875, 26496, 26496, 26496, 0, 235583, 235583, 235583, 235583, 30592, 28544, 235583, 235583, 157575, 157575, 124807]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [32632, 32632, 32632, 235639, 235631, 235615, 235583, 0, 229383, 229383, 229383, 229503, 229503, 245767, 237575, 32632, 32632, 32632]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [32504, 32504, 32504, 235639, 235631, 235615, 235583, 229383, 0, 229383, 229383, 229503, 229503, 245767, 237575, 32504, 32504, 32504]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [32248, 32248, 32248, 235639, 235631, 235615, 235583, 229383, 229383, 0, 229383, 229503, 229503, 245767, 237575, 32248, 32248, 32248]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [31736, 31736, 31736, 235639, 235631, 235615, 235583, 229383, 229383, 229383, 0, 229503, 229503, 245767, 237575, 31736, 31736, 31736]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [255878, 255877, 255875, 30592, 30592, 30592, 30592, 229503, 229503, 229503, 229503, 0, 98424, 245887, 237695, 161671, 161671, 124807]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [255878, 255877, 255875, 28544, 28544, 28544, 28544, 229503, 229503, 229503, 229503, 98424, 0, 245887, 237695, 159623, 159623, 124807]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [8184, 8184, 8184, 235639, 235631, 235615, 235583, 245767, 245767, 245767, 245767, 245887, 245887, 0, 8064, 73720, 40952, 8184]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [8184, 8184, 8184, 235639, 235631, 235615, 235583, 237575, 237575, 237575, 237575, 237695, 237695, 8064, 0, 73720, 40952, 8184]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [71800, 71800, 71800, 157575, 157575, 157575, 157575, 32632, 32504, 32248, 31736, 161671, 159623, 73720, 73720, 0, 155655, 71800]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [39032, 39032, 39032, 157575, 157575, 157575, 157575, 32632, 32504, 32248, 31736, 161671, 159623, 40952, 40952, 155655, 0, 39032]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [6264, 6264, 6264, 124807, 124807, 124807, 124807, 32632, 32504, 32248, 31736, 124807, 124807, 8184, 8184, 71800, 39032, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case12
#print axioms FleetHelpers.PairMatching.Case12.allRegular
#print axioms FleetHelpers.PairMatching.Case12.matching
