prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case04
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 145280, 147256, 147204, 147204, 147204, 147200, 259842, 116990, 116990, 116990, 145276, 116990, 116990, 243584, 227200, 194432, 116990]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [145280, 0, 147384, 147332, 147332, 147332, 147328, 114813, 125053, 125053, 125053, 145276, 116861, 135037, 235392, 219008, 186240, 125053]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [147256, 147384, 0, 114803, 114795, 114779, 143160, 261890, 250051, 250051, 250051, 114883, 255875, 118979, 147384, 147384, 147384, 120771]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [147204, 147332, 114803, 0, 12036, 12036, 143108, 261890, 250099, 250099, 250099, 114931, 255875, 119027, 245636, 229252, 196484, 120771]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [147204, 147332, 114795, 12036, 0, 12036, 143108, 261890, 250091, 250091, 250091, 114923, 255875, 119019, 245636, 229252, 196484, 120771]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [147204, 147332, 114779, 12036, 12036, 0, 143108, 261890, 250075, 250075, 250075, 114907, 255875, 119003, 245636, 229252, 196484, 120771]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [147200, 147328, 143160, 143108, 143108, 143108, 0, 261890, 118975, 118975, 118975, 114879, 255875, 118975, 245632, 229248, 196480, 118975]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [259842, 114813, 261890, 261890, 261890, 261890, 261890, 0, 11901, 11645, 11133, 145276, 2173, 135037, 127, 127, 127, 10365]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [116990, 125053, 250051, 250099, 250091, 250075, 118975, 11901, 0, 249984, 249984, 249987, 11900, 249986, 11903, 11903, 11903, 11836]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [116990, 125053, 250051, 250099, 250091, 250075, 118975, 11645, 249984, 0, 249984, 249987, 11644, 249986, 11647, 11647, 11647, 11580]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [116990, 125053, 250051, 250099, 250091, 250075, 118975, 11133, 249984, 249984, 0, 249987, 11132, 249986, 11135, 11135, 11135, 11068]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [145276, 145276, 114883, 114931, 114923, 114907, 114879, 145276, 249987, 249987, 249987, 0, 255875, 118915, 145276, 145276, 145276, 120707]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [116990, 116861, 255875, 255875, 255875, 255875, 255875, 2173, 11900, 11644, 11132, 255875, 0, 135036, 2175, 2175, 2175, 10364]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [116990, 135037, 118979, 119027, 119019, 119003, 118975, 135037, 249986, 249986, 249986, 118915, 135036, 0, 135037, 135037, 135037, 120706]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [243584, 235392, 147384, 245636, 245636, 245636, 245632, 127, 11903, 11647, 11135, 145276, 2175, 135037, 0, 123, 123, 10367]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [227200, 219008, 147384, 229252, 229252, 229252, 229248, 127, 11903, 11647, 11135, 145276, 2175, 135037, 123, 0, 123, 10367]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [194432, 186240, 147384, 196484, 196484, 196484, 196480, 127, 11903, 11647, 11135, 145276, 2175, 135037, 123, 123, 0, 10367]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [116990, 125053, 120771, 120771, 120771, 120771, 118975, 10365, 11836, 11580, 11068, 120707, 10364, 120706, 10367, 10367, 10367, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case04
#print axioms FleetHelpers.PairMatching.Case04.allRegular
#print axioms FleetHelpers.PairMatching.Case04.matching
