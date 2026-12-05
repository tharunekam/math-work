import W129CheckedCase1
import W129CheckedCase2
import W129CheckedCase3
import W129CheckedCase4
import W129CheckedCase5
import W129CheckedCase6
import W129CheckedCase7
import W129CheckedCase8
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-! Composition of the eight exact case statements for the 16-point H4 signotope. -/

theorem W129.eight_cases_suffice
    (case1 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1)
    (case2 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2)
    (case3 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3)
    (case4 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4)
    (case5 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1)
    (case6 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2)
    (case7 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3)
    (case8 : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4)
    : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1.main
    (OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.main case1 case2 case3 case4)
    (OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.main case5 case6 case7 case8)

theorem W129.finite_h4 : _root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H4 :=
  W129.eight_cases_suffice
    _root_.W129CheckedCase1.OMA.solution
    _root_.W129CheckedCase2.OMA.solution
    _root_.W129CheckedCase3.OMA.solution
    _root_.W129CheckedCase4.OMA.solution
    _root_.W129CheckedCase5.OMA.solution
    _root_.W129CheckedCase6.OMA.solution
    _root_.W129CheckedCase7.OMA.solution
    _root_.W129CheckedCase8.OMA.solution

example : _root_.OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H4 := _root_.W129.finite_h4
#print axioms _root_.W129.finite_h4
