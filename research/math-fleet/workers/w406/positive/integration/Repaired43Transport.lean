import MathFleet.W406.Repaired43.ReflectedOuter

/-! Recombine the repaired outer certificate through W114's original mathematical recurrence. -/
namespace MathFleet.W406.Repaired43

theorem witness_from_original47
    (proof47 : MathFleet.W114.Derives 45 47 1 268435456 {13, 19, 31, 43, 47}) :
    MathFleet.W114.HasWitness 46 43 2 16777216 {13, 19, 31, 43} :=
  MathFleet.W114.derives_hasWitness (ReflectedOuter.finish43 proof47)

theorem registered_from_original47
    (proof47 : MathFleet.W114.Derives 45 47 1 268435456 {13, 19, 31, 43, 47}) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 :=
  MathFleet.W114.target_iff_hasWitness.mpr (witness_from_original47 proof47)

end MathFleet.W406.Repaired43
