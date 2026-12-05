import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import RetimedSharedLink

/-! The retimed original-row certificate discharges the finite Erdős 107 goal upon its terminal conflict test. -/

theorem W40RetimedOuter.exactTarget
    (closed : ((W40PackedBoard.conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask) = true) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40RetimedOuter.cover closed
#print axioms W40RetimedOuter.exactTarget
