import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import RetimedLink

/-! The original finite H1 goal follows from the last normalized board test. -/

theorem W40FullCover.exactTarget (passes : W40FullPairs.Passed) : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := W40RetimedLink.cover passes

theorem W40RetimedOuter.exactTarget
    (closed : ((W40PackedBoard.conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask) = true) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  W40FullCover.exactTarget closed
#print axioms W40RetimedOuter.exactTarget
