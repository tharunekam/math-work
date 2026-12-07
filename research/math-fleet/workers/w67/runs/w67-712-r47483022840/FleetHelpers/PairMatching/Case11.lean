prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case11
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 31228, 31226, 261638, 261638, 261638, 261638, 261638, 261638, 98808, 98808, 510, 510, 16894, 8702, 67576, 34808, 504]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [31228, 0, 230913, 231297, 231297, 231361, 231329, 231289, 231161, 31228, 31228, 259585, 257537, 237057, 237057, 31228, 31228, 31228]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [31226, 230913, 0, 231297, 231297, 231361, 231329, 231289, 231161, 31226, 31226, 259585, 257537, 237057, 237057, 31226, 31226, 31226]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [261638, 231297, 231297, 0, 100224, 100288, 100256, 30838, 30838, 161911, 161911, 259969, 257921, 237441, 237441, 161911, 161911, 130567]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [261638, 231297, 231297, 100224, 0, 100288, 100256, 30830, 30830, 161903, 161903, 259969, 257921, 237441, 237441, 161903, 161903, 130567]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [261638, 231361, 231361, 100288, 100288, 0, 24606, 30750, 30750, 162847, 162335, 259969, 257921, 237505, 237505, 161823, 161823, 130567]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [261638, 231329, 231329, 100256, 100256, 24606, 0, 30750, 30750, 162847, 162335, 259969, 257921, 237473, 237473, 161823, 161823, 130567]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [261638, 231289, 231289, 30838, 30830, 30750, 30750, 0, 30726, 162823, 162311, 231289, 231289, 231289, 231289, 161799, 161799, 130567]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [261638, 231161, 231161, 30838, 30830, 30750, 30750, 30726, 0, 162823, 162311, 231161, 231161, 231161, 231161, 161799, 161799, 130567]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [98808, 31228, 31226, 161911, 161903, 162847, 162847, 162823, 162823, 0, 98784, 98814, 98814, 115198, 107006, 162817, 162817, 98808]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [98808, 31228, 31226, 161911, 161903, 162335, 162335, 162311, 162311, 98784, 0, 98814, 98814, 115198, 107006, 162305, 162305, 98808]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [510, 259585, 259585, 259969, 259969, 259969, 259969, 231289, 231161, 98814, 98814, 0, 126, 16510, 8318, 67582, 34814, 510]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [510, 257537, 257537, 257921, 257921, 257921, 257921, 231289, 231161, 98814, 98814, 126, 0, 16510, 8318, 67582, 34814, 510]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [16894, 237057, 237057, 237441, 237441, 237505, 237473, 231289, 231161, 115198, 115198, 16510, 16510, 0, 138753, 67582, 34814, 16894]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [8702, 237057, 237057, 237441, 237441, 237505, 237473, 231289, 231161, 107006, 107006, 8318, 8318, 138753, 0, 67582, 34814, 8702]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [67576, 31228, 31226, 161911, 161903, 161823, 161823, 161799, 161799, 162817, 162305, 67582, 67582, 67582, 67582, 0, 161793, 67576]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [34808, 31228, 31226, 161911, 161903, 161823, 161823, 161799, 161799, 162817, 162305, 34814, 34814, 34814, 34814, 161793, 0, 34808]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [504, 31228, 31226, 130567, 130567, 130567, 130567, 130567, 130567, 98808, 98808, 510, 510, 16894, 8702, 67576, 34808, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case11
#print axioms FleetHelpers.PairMatching.Case11.allRegular
#print axioms FleetHelpers.PairMatching.Case11.matching
