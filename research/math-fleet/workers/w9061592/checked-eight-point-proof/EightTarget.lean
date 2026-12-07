import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1_H2_R1
import EightCertificate

open OMA.Pentagon8 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R1_H2_R1.H1 := by
  intro col orient hcap _hcup
  by_contra hno
  have hs := satisfiable_of_counterexample col orient hcap hno
  exact Bool.noConfusion (hs.symm.trans (checked (label col)))
