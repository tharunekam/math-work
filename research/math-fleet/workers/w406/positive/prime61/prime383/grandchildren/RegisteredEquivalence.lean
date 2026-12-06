import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import MathFleet.W406.Prime383ForcedGrandchildren
import MathFleet.W114.WitnessDerives

/-! Necessity and sufficiency for the full four-state frontier of the 102-row
prime-383 reduction. Its registered parent is identified with W114's original
witness family by definitional equality. -/
open Finset

namespace MathFleet.W406.Prime383ForcedGrandchildren

theorem registered_iff :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 ↔
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 ∧
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 ∧
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  constructor
  · intro h
    change MathFleet.W114.HasWitness 41 383 0 70368744177664 {13,43,47,61,127,151,383} at h
    obtain ⟨a,b,c,d⟩ := necessary (l:=39) (MathFleet.W114.hasWitness_derives h)
    change MathFleet.W114.HasWitness 39 751 0 9007199254740992 {13,43,127,151,383,487,751} ∧
      MathFleet.W114.HasWitness 39 1531 0 2251799813685248 {13,43,47,127,151,487,1531} ∧
      MathFleet.W114.HasWitness 39 1117 0 2251799813685248 {61,127,151,383,751,1117} ∧
      MathFleet.W114.HasWitness 39 1531 0 4503599627370496 {13,43,61,127,151,751,1531}
    exact ⟨MathFleet.W114.derives_hasWitness a, MathFleet.W114.derives_hasWitness b,
      MathFleet.W114.derives_hasWitness c, MathFleet.W114.derives_hasWitness d⟩
  · rintro ⟨a,b,c,d⟩
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.main a b c d

end MathFleet.W406.Prime383ForcedGrandchildren
