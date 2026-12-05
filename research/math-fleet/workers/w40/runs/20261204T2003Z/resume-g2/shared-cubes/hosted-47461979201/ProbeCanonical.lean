import ProbeRemaining349
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Link the checked 349-case residual to the original Erdős 107 reduction. -/

theorem W40Probed349.exactTarget (p : ∀ i ∈ ProbeRemaining349.pending,W40ProbeScope.Claim i) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := ProbeRemaining349.cover p
#print axioms W40Probed349.exactTarget
