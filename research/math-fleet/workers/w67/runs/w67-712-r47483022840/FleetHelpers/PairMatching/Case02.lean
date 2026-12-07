prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case02
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 444, 233026, 101954, 101954, 101954, 29116, 261698, 261698, 160188, 160188, 160188, 257984, 253888, 245696, 225724, 192956, 130948]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [444, 0, 233025, 101953, 101953, 101953, 29116, 261697, 261697, 160188, 160188, 160188, 257984, 253888, 245696, 225724, 192956, 130948]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [233026, 233025, 0, 233024, 233024, 233024, 233019, 261632, 261632, 29179, 29179, 29179, 257920, 253824, 245632, 29179, 29179, 29179]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [101954, 101953, 233024, 0, 101952, 101952, 29111, 261696, 261696, 160183, 160183, 160183, 257984, 253888, 245696, 160183, 160183, 130948]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [101954, 101953, 233024, 101952, 0, 101952, 29103, 261696, 261696, 160175, 160175, 160175, 257984, 253888, 245696, 160175, 160175, 130948]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [101954, 101953, 233024, 101952, 101952, 0, 29087, 261696, 261696, 160159, 160159, 160159, 257984, 253888, 245696, 160159, 160159, 130948]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [29116, 29116, 233019, 29111, 29103, 29087, 0, 233019, 233019, 160132, 160132, 160132, 233019, 233019, 233019, 225668, 192900, 130948]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [261698, 261697, 261632, 261696, 261696, 261696, 233019, 0, 258048, 101503, 100991, 99967, 319, 319, 319, 3967, 3967, 383]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [261698, 261697, 261632, 261696, 261696, 261696, 233019, 258048, 0, 101503, 100991, 99967, 191, 191, 191, 3839, 3839, 255]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [160188, 160188, 29179, 160183, 160175, 160159, 160132, 101503, 101503, 0, 160128, 160128, 101503, 101503, 101503, 225664, 192896, 101499]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [160188, 160188, 29179, 160183, 160175, 160159, 160132, 100991, 100991, 160128, 0, 160128, 100991, 100991, 100991, 225664, 192896, 100987]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [160188, 160188, 29179, 160183, 160175, 160159, 160132, 99967, 99967, 160128, 160128, 0, 99967, 99967, 99967, 225664, 192896, 99963]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [257984, 257984, 257920, 257984, 257984, 257984, 233019, 319, 191, 101503, 100991, 99967, 0, 63, 63, 3711, 3711, 127]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [253888, 253888, 253824, 253888, 253888, 253888, 233019, 319, 191, 101503, 100991, 99967, 63, 0, 63, 3711, 3711, 127]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [245696, 245696, 245632, 245696, 245696, 245696, 233019, 319, 191, 101503, 100991, 99967, 63, 63, 0, 3711, 3711, 127]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [225724, 225724, 29179, 160183, 160175, 160159, 225668, 3967, 3839, 225664, 225664, 225664, 3711, 3711, 3711, 0, 3651, 3707]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [192956, 192956, 29179, 160183, 160175, 160159, 192900, 3967, 3839, 192896, 192896, 192896, 3711, 3711, 3711, 3651, 0, 3707]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [130948, 130948, 29179, 130948, 130948, 130948, 130948, 383, 255, 101499, 100987, 99963, 127, 127, 127, 3707, 3707, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case02
#print axioms FleetHelpers.PairMatching.Case02.allRegular
#print axioms FleetHelpers.PairMatching.Case02.matching
