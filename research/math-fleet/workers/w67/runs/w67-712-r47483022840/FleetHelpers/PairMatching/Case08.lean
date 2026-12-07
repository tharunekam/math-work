prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case08
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 73212, 104954, 46070, 177102, 177102, 39870, 85374, 85246, 85112, 177026, 177094, 85118, 85048, 177024, 85116, 177030, 85040]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [73212, 0, 189953, 257537, 257569, 257553, 255489, 193025, 193025, 72188, 223357, 255545, 189313, 73212, 73212, 6652, 159353, 73212]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [104954, 189953, 0, 224769, 224801, 224785, 222721, 194049, 194049, 104954, 104954, 222777, 190337, 104954, 104954, 161667, 159353, 104954]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [46070, 257537, 224769, 0, 216097, 216081, 224257, 261633, 261633, 193927, 37878, 4598, 257921, 185287, 46070, 227203, 37366, 46070]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [177102, 257569, 224801, 216097, 0, 462, 224289, 261665, 261665, 193927, 37838, 4558, 257921, 185287, 46030, 227203, 37326, 46031]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [177102, 257553, 224785, 216081, 462, 0, 224273, 261649, 261649, 193927, 37838, 4558, 257921, 185287, 46030, 227203, 37326, 46031]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [39870, 255489, 222721, 224257, 224289, 224273, 0, 259585, 259585, 193927, 39870, 222265, 255873, 39870, 39870, 227203, 39358, 39870]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [85374, 193025, 194049, 261633, 261665, 261649, 259585, 0, 176641, 67966, 223357, 255545, 382, 68990, 199807, 2430, 159353, 85374]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [85246, 193025, 194049, 261633, 261665, 261649, 259585, 176641, 0, 67838, 223357, 255545, 254, 68862, 199807, 2302, 159353, 85246]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [85112, 72188, 104954, 193927, 193927, 193927, 193927, 67966, 67838, 0, 223353, 193927, 67710, 68728, 199801, 67708, 193927, 85112]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [177026, 223357, 104954, 37878, 37838, 37838, 39870, 223357, 223357, 223353, 0, 37830, 223357, 185219, 45954, 223357, 37766, 45955]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [177094, 255545, 222777, 4598, 4558, 4558, 222265, 255545, 255545, 193927, 37830, 0, 255545, 185287, 46022, 227203, 37318, 46023]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [85118, 189313, 190337, 257921, 257921, 257921, 255873, 382, 254, 67710, 223357, 255545, 0, 68734, 199807, 2174, 159353, 85118]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [85048, 73212, 104954, 185287, 185287, 185287, 39870, 68990, 68862, 68728, 185219, 185287, 68734, 0, 199737, 68732, 185223, 85048]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [177024, 73212, 104954, 46070, 46030, 46030, 39870, 199807, 199807, 199801, 45954, 46022, 199807, 199737, 0, 199805, 45958, 45953]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [85116, 6652, 161667, 227203, 227203, 227203, 227203, 2430, 2302, 67708, 223357, 227203, 2174, 68732, 199805, 0, 159353, 85116]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [177030, 159353, 159353, 37366, 37326, 37326, 39358, 159353, 159353, 193927, 37766, 37318, 159353, 185223, 45958, 159353, 0, 45959]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [85040, 73212, 104954, 46070, 46031, 46031, 39870, 85374, 85246, 85112, 45955, 46023, 85118, 85048, 45953, 85116, 45959, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case08
#print axioms FleetHelpers.PairMatching.Case08.allRegular
#print axioms FleetHelpers.PairMatching.Case08.matching
