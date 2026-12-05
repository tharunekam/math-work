import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import ActualJoined
/-! Finite coloring proof for the indicated Erdős 107 reduction hypothesis. -/
theorem W40FullCover.exactTarget (passes : W40FullPairs.Passed) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40FullCover.cover passes
namespace W40Joint
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def checked : PLift (closed = true) := ⟨by decide +kernel⟩
end W40Joint
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40FullCover.exactTarget W40Joint.checked.down

#print axioms OMA.solution
