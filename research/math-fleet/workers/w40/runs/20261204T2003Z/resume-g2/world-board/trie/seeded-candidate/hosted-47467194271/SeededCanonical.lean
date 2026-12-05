import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import SeededCover
import RowAudit

/-! Bind the verified cached-seed covering theorem to the original upstream geometric proposition. -/

theorem W40SeededCover.exactTarget (passes : W40SeededCheck.Passed) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40SeededCover.fromChecks passes

theorem W40SeededCover.ofClosed (closed : W40SeededCheck.closed = true) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40SeededCover.exactTarget ⟨W40Joint.audited, closed⟩

#print axioms W40SeededCover.exactTarget
#print axioms W40SeededCover.ofClosed
