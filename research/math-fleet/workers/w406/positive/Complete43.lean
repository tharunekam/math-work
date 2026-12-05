import MathFleet.W406.Forest47.Root
import MathFleet.W406.ReflectedOuter

/-! Reassemble W114's finite prime-43 case from its original zero cut obligations. -/
namespace MathFleet.W406.Complete43
open MathFleet.W114

theorem finish43 (cuts : Forest47.CutProofs) :
    Derives 46 43 2 16777216 {13,19,31,43} :=
  ReflectedOuter.finish43 (Forest47.finish47 cuts)

/-- The exact registered H2 follows from the original zero tree obligations. -/
theorem registered_of_zero_cuts (cuts : Forest47.CutProofs) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  apply MathFleet.W114.target_iff_hasWitness.mpr
  apply MathFleet.W114.derives_hasWitness
  exact finish43 cuts

end MathFleet.W406.Complete43
