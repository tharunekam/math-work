import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1
import CountTransfer

namespace Erdos142Interval90

/-- The only finite obligation needed to close the registered interval step. -/
def BooleanUpper : Prop :=
  ∀ s : Nat → Bool, FourTermInterval.Free s 90 → FourTermInterval.count s 0 90 ≤ 40

theorem canonical_of_boolean_upper (h : BooleanUpper) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1.H1 :=
  FourAP90.intervalBound_of_count h

end Erdos142Interval90
