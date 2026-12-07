prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case06
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 123388, 119290, 119286, 257550, 257550, 257550, 257550, 257550, 7664, 7152, 6128, 257548, 4594, 4606, 4606, 4606, 4592]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [123388, 0, 146945, 146945, 139233, 139217, 138801, 138801, 138801, 123388, 123388, 123388, 123388, 253453, 245249, 228865, 196097, 123388]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [119290, 146945, 0, 142849, 147425, 147409, 146993, 146993, 146993, 119290, 119290, 119290, 135155, 115194, 241153, 224769, 192001, 119290]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [119286, 146945, 142849, 0, 147425, 147409, 146993, 146993, 146993, 119286, 119286, 119286, 135155, 115190, 241153, 224769, 192001, 119286]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [257550, 139233, 147425, 147425, 0, 114702, 115086, 115022, 114894, 253967, 253967, 253967, 122894, 253453, 147425, 147425, 147425, 126479]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [257550, 139217, 147409, 147409, 114702, 0, 115086, 115022, 114894, 253967, 253967, 253967, 122894, 253453, 147409, 147409, 147409, 126479]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [257550, 138801, 146993, 146993, 115086, 115086, 0, 7728, 7728, 254351, 254351, 254351, 123278, 253453, 245297, 228913, 196145, 126479]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [257550, 138801, 146993, 146993, 115022, 115022, 7728, 0, 7728, 254287, 254287, 254287, 123214, 253453, 245297, 228913, 196145, 126479]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [257550, 138801, 146993, 146993, 114894, 114894, 7728, 7728, 0, 254159, 254159, 254159, 123086, 253453, 245297, 228913, 196145, 126479]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [7664, 123388, 119290, 119286, 253967, 253967, 254351, 254287, 254159, 0, 253953, 253953, 253965, 7666, 7678, 7678, 7678, 7664]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [7152, 123388, 119290, 119286, 253967, 253967, 254351, 254287, 254159, 253953, 0, 253953, 253965, 7154, 7166, 7166, 7166, 7152]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [6128, 123388, 119290, 119286, 253967, 253967, 254351, 254287, 254159, 253953, 253953, 0, 253965, 6130, 6142, 6142, 6142, 6128]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [257548, 123388, 135155, 135155, 122894, 122894, 123278, 123214, 123086, 253965, 253965, 253965, 0, 135155, 135155, 135155, 135155, 126477]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [4594, 253453, 115194, 115190, 253453, 253453, 253453, 253453, 253453, 7666, 7154, 6130, 135155, 0, 510, 510, 510, 4594]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [4606, 245249, 241153, 241153, 147425, 147409, 245297, 245297, 245297, 7678, 7166, 6142, 135155, 510, 0, 462, 462, 4606]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [4606, 228865, 224769, 224769, 147425, 147409, 228913, 228913, 228913, 7678, 7166, 6142, 135155, 510, 462, 0, 462, 4606]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [4606, 196097, 192001, 192001, 147425, 147409, 196145, 196145, 196145, 7678, 7166, 6142, 135155, 510, 462, 462, 0, 4606]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [4592, 123388, 119290, 119286, 126479, 126479, 126479, 126479, 126479, 7664, 7152, 6128, 126477, 4594, 4606, 4606, 4606, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case06
#print axioms FleetHelpers.PairMatching.Case06.allRegular
#print axioms FleetHelpers.PairMatching.Case06.matching
