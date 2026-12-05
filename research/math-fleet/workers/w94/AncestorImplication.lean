import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1

/-!
# Erdős 1052 ancestor implication

The ancestor's H1 bound applies after forgetting the five additional hypotheses
in the descendant H1. The witness for the bound is preserved.
-/

namespace W94

theorem ancestor_implies_w35
    (prior : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1.H1 := by
  rcases prior with ⟨A, bound⟩
  exact ⟨A, fun n h hS he h4 h128 sieve h15 h25 h27 _ _ _ _ _ =>
    bound n h hS he h4 h128 sieve h15 h25 h27⟩

end W94
