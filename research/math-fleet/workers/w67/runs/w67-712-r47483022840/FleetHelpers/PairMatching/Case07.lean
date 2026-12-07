prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case07
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 261644, 8186, 8182, 261644, 261644, 261644, 261644, 261644, 510, 6654, 5630, 3582, 66034, 66034, 66034, 57842, 498]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [261644, 0, 254337, 254337, 123360, 123344, 123312, 7804, 7804, 261505, 254849, 254849, 254849, 138877, 138877, 138877, 138877, 130573]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [8186, 254337, 0, 253953, 254433, 254417, 254385, 254323, 254195, 261121, 254465, 254465, 254465, 8186, 8186, 8186, 8186, 8186]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [8182, 254337, 253953, 0, 254433, 254417, 254385, 254323, 254195, 261121, 254465, 254465, 254465, 8182, 8182, 8182, 8182, 8182]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [261644, 123360, 254433, 254433, 0, 7182, 7182, 7694, 7694, 261505, 254945, 254945, 254945, 187919, 179727, 163343, 138767, 130573]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [261644, 123344, 254417, 254417, 7182, 0, 7182, 7694, 7694, 261505, 254929, 254929, 254929, 187919, 179727, 163343, 138767, 130573]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [261644, 123312, 254385, 254385, 7182, 7182, 0, 7694, 7694, 261505, 254897, 254897, 254897, 187919, 179727, 163343, 138767, 130573]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [261644, 7804, 254323, 254323, 7694, 7694, 7694, 0, 7692, 254323, 254323, 254323, 254323, 187917, 179725, 163341, 138765, 130573]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [261644, 7804, 254195, 254195, 7694, 7694, 7694, 7692, 0, 254195, 254195, 254195, 254195, 187917, 179725, 163341, 138765, 130573]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [510, 261505, 261121, 261121, 261505, 261505, 261505, 254323, 254195, 0, 6270, 5246, 3198, 66046, 66046, 66046, 57854, 510]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [6654, 254849, 254465, 254465, 254945, 254929, 254897, 254323, 254195, 6270, 0, 188929, 188929, 72190, 72190, 72190, 57854, 6654]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [5630, 254849, 254465, 254465, 254945, 254929, 254897, 254323, 254195, 5246, 188929, 0, 188929, 71166, 71166, 71166, 57854, 5630]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [3582, 254849, 254465, 254465, 254945, 254929, 254897, 254323, 254195, 3198, 188929, 188929, 0, 69118, 69118, 69118, 57854, 3582]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [66034, 138877, 8186, 8182, 187919, 187919, 187919, 187917, 187917, 66046, 72190, 71166, 69118, 0, 66032, 66032, 187905, 66034]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [66034, 138877, 8186, 8182, 179727, 179727, 179727, 179725, 179725, 66046, 72190, 71166, 69118, 66032, 0, 66032, 179713, 66034]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [66034, 138877, 8186, 8182, 163343, 163343, 163343, 163341, 163341, 66046, 72190, 71166, 69118, 66032, 66032, 0, 163329, 66034]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [57842, 138877, 8186, 8182, 138767, 138767, 138767, 138765, 138765, 57854, 57854, 57854, 57854, 187905, 179713, 163329, 0, 57842]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [498, 130573, 8186, 8182, 130573, 130573, 130573, 130573, 130573, 510, 6654, 5630, 3582, 66034, 66034, 66034, 57842, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case07
#print axioms FleetHelpers.PairMatching.Case07.allRegular
#print axioms FleetHelpers.PairMatching.Case07.matching
