prelude
import FleetHelpers.PairMatching.Core
namespace FleetHelpers.PairMatching.Case00
open FleetHelpers.PairMatching
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row00 : List Nat := [0, 8188, 8186, 8182, 69614, 69598, 61886, 192638, 192638, 192574, 192574, 192574, 69582, 69568, 69568, 69568, 192560, 69504]
theorem degree00 : regular row00 = true := by decide +kernel
def row01 : List Nat := [8188, 0, 253953, 253953, 258049, 258049, 257537, 257793, 257665, 257473, 256961, 255937, 254001, 8188, 8188, 8188, 8188, 8188]
theorem degree01 : regular row01 = true := by decide +kernel
def row02 : List Nat := [8186, 253953, 0, 253953, 258049, 258049, 257537, 257793, 257665, 257473, 256961, 255937, 254001, 8186, 8186, 8186, 8186, 8186]
theorem degree02 : regular row02 = true := by decide +kernel
def row03 : List Nat := [8182, 253953, 253953, 0, 258049, 258049, 257537, 257793, 257665, 257473, 256961, 255937, 254001, 8182, 8182, 8182, 8182, 8182]
theorem degree03 : regular row03 = true := by decide +kernel
def row04 : List Nat := [69614, 258049, 258049, 258049, 0, 192513, 261633, 261889, 261761, 257473, 256961, 255937, 494, 4078, 4078, 4078, 135119, 69614]
theorem degree04 : regular row04 = true := by decide +kernel
def row05 : List Nat := [69598, 258049, 258049, 258049, 192513, 0, 261633, 261889, 261761, 257473, 256961, 255937, 478, 4062, 4062, 4062, 135119, 69598]
theorem degree05 : regular row05 = true := by decide +kernel
def row06 : List Nat := [61886, 257537, 257537, 257537, 261633, 261633, 0, 200449, 200321, 4542, 4542, 4542, 257585, 249919, 241727, 225343, 61886, 61886]
theorem degree06 : regular row06 = true := by decide +kernel
def row07 : List Nat := [192638, 257793, 257793, 257793, 261889, 261889, 200449, 0, 126, 4222, 4222, 4222, 257585, 249919, 241727, 225343, 61566, 61567]
theorem degree07 : regular row07 = true := by decide +kernel
def row08 : List Nat := [192638, 257665, 257665, 257665, 261761, 261761, 200321, 126, 0, 4222, 4222, 4222, 257585, 249919, 241727, 225343, 61566, 61567]
theorem degree08 : regular row08 = true := by decide +kernel
def row09 : List Nat := [192574, 257473, 257473, 257473, 257473, 257473, 4542, 4222, 4222, 0, 4158, 4158, 257473, 249919, 241727, 225343, 61502, 61503]
theorem degree09 : regular row09 = true := by decide +kernel
def row10 : List Nat := [192574, 256961, 256961, 256961, 256961, 256961, 4542, 4222, 4222, 4158, 0, 4158, 256961, 249919, 241727, 225343, 61502, 61503]
theorem degree10 : regular row10 = true := by decide +kernel
def row11 : List Nat := [192574, 255937, 255937, 255937, 255937, 255937, 4542, 4222, 4222, 4158, 4158, 0, 255937, 249919, 241727, 225343, 61502, 61503]
theorem degree11 : regular row11 = true := by decide +kernel
def row12 : List Nat := [69582, 254001, 254001, 254001, 494, 478, 257585, 257585, 257585, 257473, 256961, 255937, 0, 4046, 4046, 4046, 135119, 69582]
theorem degree12 : regular row12 = true := by decide +kernel
def row13 : List Nat := [69568, 8188, 8186, 8182, 4078, 4062, 249919, 249919, 249919, 249919, 249919, 249919, 4046, 0, 4032, 4032, 135105, 69568]
theorem degree13 : regular row13 = true := by decide +kernel
def row14 : List Nat := [69568, 8188, 8186, 8182, 4078, 4062, 241727, 241727, 241727, 241727, 241727, 241727, 4046, 4032, 0, 4032, 135105, 69568]
theorem degree14 : regular row14 = true := by decide +kernel
def row15 : List Nat := [69568, 8188, 8186, 8182, 4078, 4062, 225343, 225343, 225343, 225343, 225343, 225343, 4046, 4032, 4032, 0, 135105, 69568]
theorem degree15 : regular row15 = true := by decide +kernel
def row16 : List Nat := [192560, 8188, 8186, 8182, 135119, 135119, 61886, 61566, 61566, 61502, 61502, 61502, 135119, 135105, 135105, 135105, 0, 61489]
theorem degree16 : regular row16 = true := by decide +kernel
def row17 : List Nat := [69504, 8188, 8186, 8182, 69614, 69598, 61886, 61567, 61567, 61503, 61503, 61503, 69582, 69568, 69568, 69568, 61489, 0]
theorem degree17 : regular row17 = true := by decide +kernel
def links : List (List Nat) := [row00,row01,row02,row03,row04,row05,row06,row07,row08,row09,row10,row11,row12,row13,row14,row15,row16,row17]
theorem allRegular : rows links = true := by
  simp only [links,rows,degree00,degree01,degree02,degree03,degree04,degree05,degree06,degree07,degree08,degree09,degree10,degree11,degree12,degree13,degree14,degree15,degree16,degree17]
  all_goals decide
theorem matching : disjointThree links (0,1) (2,3) (4,5) = true := by decide +kernel
end
end FleetHelpers.PairMatching.Case00
#print axioms FleetHelpers.PairMatching.Case00.allRegular
#print axioms FleetHelpers.PairMatching.Case00.matching
