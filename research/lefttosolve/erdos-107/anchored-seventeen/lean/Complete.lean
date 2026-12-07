import Case140_H1
import Case140_H2
import Case140_H3
import Case250_H3
import Case389_H1
import Case389_H2
import Case245_H1
import Case245_H2
import Case245_H3
import Case245_H4

/-! Joint verification of four branches of the reduction in upstream PR 168722.
W140, W245, W250 and W389 supplied the four disjoint branch proofs. -/

namespace E107Joint

theorem case1 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1_H1_R1.main
    Case140_H1.closed Case140_H2.closed Case140_H3.closed

theorem case2 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1.main
    OMA.closedW245H1 OMA.closedW245H2 OMA.closedW245H3 OMA.closedW245H4

theorem case3 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H3 :=
  Case250_H3.closed

theorem case4 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1.main
    Case389_H1.closed Case389_H2.closed

theorem parent : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.main case1 case2 case3 case4

end E107Joint

#print axioms E107Joint.case1
#print axioms E107Joint.case2
#print axioms E107Joint.case3
#print axioms E107Joint.case4
#print axioms E107Joint.parent
