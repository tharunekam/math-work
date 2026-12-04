import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Complete

/-! # Worker proof of the finite Erdős 107 coloring reduction

`Complete` links the 150 checked geometric cases against the canonical definition of `H1`.
Credit: @tharunekam.
-/

/-- The W40 case proof instantiated at the upstream finite coloring statement. -/
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40Complete.solution

#print axioms OMA.solution
