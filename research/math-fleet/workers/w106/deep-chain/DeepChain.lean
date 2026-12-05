import DeepChainInputs.Prior
import DeepChainInputs.L2
import DeepChainInputs.CRT

/-!
Complete the two remaining implications identified in LordMike's upstream issue 13834.
The imported third-step refutation is LordMike's. The merged H1 proofs are credited to
DevinWatson (second moment) and santiemanuel (CRT). The reduction implications are
santiemanuel's. Each declaration below has the exact type of the negated canonical H2.
-/

namespace Erdos687DeepChain

theorem not_multiplicity :
    ¬ OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h => OMA.disproof
    (OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1.main OMA.w106_l2_sibling h)

theorem not_amplification :
    ¬ OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h => not_multiplicity
    (OMA.R_Erdos687_erdos_687_parts_iii_R1_H2_R1_H2_R1_H2_R1_H2_R1.main OMA.w106_crt_sibling h)

end Erdos687DeepChain

#print axioms OMA.disproof
#print axioms OMA.w106_l2_sibling
#print axioms OMA.w106_crt_sibling
#print axioms Erdos687DeepChain.not_multiplicity
#print axioms Erdos687DeepChain.not_amplification
