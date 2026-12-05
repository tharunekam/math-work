import MathFleet.W114.SmallForest
import MathFleet.W114.Branch47Upper

/-! The finite witness for the 19 to 31 to 43 branch in TheBarLab's reduction #94062. -/

namespace OMA

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  apply MathFleet.W114.target_iff_hasWitness.mpr
  apply MathFleet.W114.derives_hasWitness
  exact MathFleet.W114.SmallForest.finish43
    MathFleet.W114.Branch47Upper.closed_45_47_1_268435456_13_19_31_43_47

end OMA
