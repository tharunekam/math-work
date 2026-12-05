import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import ActualJoined
/-! Finite coloring proof for the indicated Erdős 107 reduction hypothesis. -/
theorem W40FullCover.exactTarget (passes : W40FullPairs.Passed) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40FullCover.cover passes
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40FullCover.exactTarget W40Joint.checked.down

#print axioms OMA.solution
