prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case14
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 2016, 2016, 2016, 2016, 260126, 260126, 260126, 260126, 260126, 260126, 128992, 126944, 122848, 114656, 98272, 65504, 2016]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [2016, 0, 2016, 2016, 2016, 260125, 260125, 260125, 260125, 260125, 260125, 128992, 126944, 122848, 114656, 98272, 65504, 2016]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [2016, 2016, 0, 2016, 2016, 260123, 260123, 260123, 260123, 260123, 260123, 128992, 126944, 122848, 114656, 98272, 65504, 2016]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [2016, 2016, 2016, 0, 2016, 260119, 260119, 260119, 260119, 260119, 260119, 128992, 126944, 122848, 114656, 98272, 65504, 2016]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [2016, 2016, 2016, 2016, 0, 260111, 260111, 260111, 260111, 260111, 260111, 128992, 126944, 122848, 114656, 98272, 65504, 2016]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [260126, 260125, 260123, 260119, 260111, 0, 129024, 129024, 129024, 129024, 129024, 133087, 133087, 133087, 133087, 133087, 133087, 129055]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [260126, 260125, 260123, 260119, 260111, 129024, 0, 129024, 129024, 129024, 129024, 133055, 133055, 133055, 133055, 133055, 133055, 129055]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [260126, 260125, 260123, 260119, 260111, 129024, 129024, 0, 129024, 129024, 129024, 132991, 132991, 132991, 132991, 132991, 132991, 129055]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [260126, 260125, 260123, 260119, 260111, 129024, 129024, 129024, 0, 129024, 129024, 132863, 132863, 132863, 132863, 132863, 132863, 129055]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [260126, 260125, 260123, 260119, 260111, 129024, 129024, 129024, 129024, 0, 129024, 132607, 132607, 132607, 132607, 132607, 132607, 129055]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [260126, 260125, 260123, 260119, 260111, 129024, 129024, 129024, 129024, 129024, 0, 132095, 132095, 132095, 132095, 132095, 132095, 129055]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [128992, 128992, 128992, 128992, 128992, 133087, 133055, 132991, 132863, 132607, 132095, 0, 131103, 131103, 131103, 131103, 131103, 128992]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [126944, 126944, 126944, 126944, 126944, 133087, 133055, 132991, 132863, 132607, 132095, 131103, 0, 131103, 131103, 131103, 131103, 126944]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [122848, 122848, 122848, 122848, 122848, 133087, 133055, 132991, 132863, 132607, 132095, 131103, 131103, 0, 131103, 131103, 131103, 122848]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [114656, 114656, 114656, 114656, 114656, 133087, 133055, 132991, 132863, 132607, 132095, 131103, 131103, 131103, 0, 131103, 131103, 114656]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [98272, 98272, 98272, 98272, 98272, 133087, 133055, 132991, 132863, 132607, 132095, 131103, 131103, 131103, 131103, 0, 131103, 98272]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [65504, 65504, 65504, 65504, 65504, 133087, 133055, 132991, 132863, 132607, 132095, 131103, 131103, 131103, 131103, 131103, 0, 65504]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [2016, 2016, 2016, 2016, 2016, 129055, 129055, 129055, 129055, 129055, 129055, 128992, 126944, 122848, 114656, 98272, 65504, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case14
#print axioms FleetHelpers.PairMatching.Case14.allRegular
#print axioms FleetHelpers.PairMatching.Case14.matching
