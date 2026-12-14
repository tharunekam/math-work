import E107Quadrant3Close5a57

/-!
# Literal type and recursive-axiom checks for the third-quadrant assembly

Session sess-20261214-0558-5a57.

These five checks state the reducer, three premises, and final conclusion
using their complete original public types. Each printed axiom set must
remain within propext, Classical.choice, and Quot.sound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

example :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H1 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H2 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H3 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.main

example :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H1 :=
  E107Group512_8738.closed

example :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H2 :=
  E107Group657Df99.closed

example :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H3 :=
  E107Group716_8f15.closed

example :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H3 :=
  E107Quadrant3_5a57.closed

#print axioms OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.main
#print axioms E107Group512_8738.closed
#print axioms E107Group657Df99.closed
#print axioms E107Group716_8f15.closed
#print axioms E107Quadrant3_5a57.closed
