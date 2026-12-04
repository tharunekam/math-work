import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Green14Full

example : Green14Search.ExactH1 =
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := rfl

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  Green14Search.canonicalChild

#print axioms OMA.solution
