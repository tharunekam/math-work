import MathFleet.W114.FourBranches
import MathFleet.W114.Branch61Upper
import MathFleet.W114.Branch47Upper

/-! The complete positive witness for H2 of TheBarLab's reduction #94062. -/

namespace OMA

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  apply MathFleet.W114.target_iff_hasWitness.mpr
  apply MathFleet.W114.derives_hasWitness
  exact MathFleet.W114.row_46_43_2_16777216_13_19_31_43
    MathFleet.W114.Branch47Upper.closed_45_47_1_268435456_13_19_31_43_47
    MathFleet.W114.Branch61Upper.closed_45_61_2_33554432_13_19_43_61
    MathFleet.W114.closed_45_71_0_134217728_13_19_31_43_71
    MathFleet.W114.closed_45_103_2_134217728_19_31_43_103
    MathFleet.W114.closed_45_113_1_33554432_13_31_43_113
    MathFleet.W114.closed_45_127_2_2147483648_13_19_31_43_127

end OMA
