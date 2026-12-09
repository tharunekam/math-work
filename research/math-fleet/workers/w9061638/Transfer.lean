import EightMain
import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H2_R1

/-- The verified eight-point theorem also covers the registered three- and four-distance cases. -/
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro A hcard _ _
  exact Erdos132.DiameterSeparation.two_rare_of_card_eight A hcard
