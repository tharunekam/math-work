import W844FifthArithmetic
import W844InputPart1
import W844InputPart2
import W844InputPart4
import W844InputWindow3
import W844InputWindow4
import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-! Bind the two 61-row interval certificates to the exact registered conclusions. The five other component proofs are the original, previously stock-accepted source files on the clean public fork. -/

namespace W844Fifth

theorem close (firstTwo : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 ∧ OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2) :
    OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H4 ∧ Nat.primeCounting 30110134441897 = 1003670521508 := by
  have middle : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H3 :=
    OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.main firstTwo.1 firstTwo.2 W844InputWindow3.result W844InputWindow4.result
  exact ⟨OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.main W844InputPart1.result W844InputPart2.result middle W844InputPart4.result,
    exact4 W844InputPart1.result W844InputPart2.result middle W844InputPart4.result⟩

end W844Fifth

#print axioms W844Fifth.close
