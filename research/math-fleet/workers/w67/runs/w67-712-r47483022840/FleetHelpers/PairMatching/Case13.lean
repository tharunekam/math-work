prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case13
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 82040, 82040, 180102, 180102, 180102, 180102, 32632, 48888, 89592, 89080, 88056, 86008, 82424, 179846, 82296, 179718, 82040]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [82040, 0, 82040, 180101, 180101, 180101, 180101, 32632, 48888, 89592, 89080, 88056, 86008, 82424, 179845, 82296, 179717, 82040]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [82040, 82040, 0, 180099, 180099, 180099, 180099, 32632, 48888, 89592, 89080, 88056, 86008, 82424, 179843, 82296, 179715, 82040]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [180102, 180101, 180099, 0, 8064, 8064, 8064, 245879, 213111, 254071, 254071, 254071, 254071, 253447, 16256, 212615, 49024, 49031]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [180102, 180101, 180099, 8064, 0, 8064, 8064, 245871, 213103, 254063, 254063, 254063, 254063, 253447, 16256, 212615, 49024, 49031]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [180102, 180101, 180099, 8064, 8064, 0, 8064, 245855, 213087, 254047, 254047, 254047, 254047, 253447, 16256, 212615, 49024, 49031]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [180102, 180101, 180099, 8064, 8064, 8064, 0, 245823, 213055, 254015, 254015, 254015, 254015, 253447, 16256, 212615, 49024, 49031]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [32632, 32632, 32632, 245879, 245871, 245855, 245823, 0, 245767, 237575, 237575, 237575, 237575, 237063, 229759, 32632, 32632, 32632]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [48888, 48888, 48888, 213111, 213103, 213087, 213055, 245767, 0, 253959, 253959, 253959, 253959, 253447, 16120, 212615, 48888, 48888]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [89592, 89592, 89592, 254071, 254063, 254047, 254015, 237575, 253959, 0, 172039, 172039, 172039, 7672, 229759, 24056, 147967, 89592]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [89080, 89080, 89080, 254071, 254063, 254047, 254015, 237575, 253959, 172039, 0, 172039, 172039, 7160, 229759, 23544, 147967, 89080]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [88056, 88056, 88056, 254071, 254063, 254047, 254015, 237575, 253959, 172039, 172039, 0, 172039, 6136, 229759, 22520, 147967, 88056]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [86008, 86008, 86008, 254071, 254063, 254047, 254015, 237575, 253959, 172039, 172039, 172039, 0, 4088, 229759, 20472, 147967, 86008]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [82424, 82424, 82424, 253447, 253447, 253447, 253447, 237063, 253447, 7672, 7160, 6136, 4088, 0, 229759, 16888, 147967, 82424]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [179846, 179845, 179843, 16256, 16256, 16256, 16256, 229759, 16120, 229759, 229759, 229759, 229759, 229759, 0, 212615, 48768, 48775]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [82296, 82296, 82296, 212615, 212615, 212615, 212615, 32632, 212615, 24056, 23544, 22520, 20472, 16888, 212615, 0, 147839, 82296]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [179718, 179717, 179715, 49024, 49024, 49024, 49024, 32632, 48888, 147967, 147967, 147967, 147967, 147967, 48768, 147839, 0, 48647]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [82040, 82040, 82040, 49031, 49031, 49031, 49031, 32632, 48888, 89592, 89080, 88056, 86008, 82424, 48775, 82296, 48647, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case13
#print axioms FleetHelpers.PairMatching.Case13.allRegular
#print axioms FleetHelpers.PairMatching.Case13.matching
