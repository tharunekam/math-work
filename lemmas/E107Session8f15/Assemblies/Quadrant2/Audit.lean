import E107Quadrant2Assembly8f15

/-!
Literal input, output, expanded range and named-axiom inspection for
sess-20261214-0409-8f15's exact second-quadrant integration.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H1 :=
  E107Group256_8738.closed

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H2 :=
  E107Group366_82f0.closed

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H3 :=
  E107Group376_8f15.closed

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H4 :=
  E107Group434Df99.closed

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H1 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H2 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H3 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H4 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.main

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H2 :=
  E107Quadrant2_8f15.closed

example : ∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i :=
  E107Quadrant2_8f15.closed

#print axioms E107Group256_8738.closed
#print axioms E107Group366_82f0.closed
#print axioms E107Group376_8f15.closed
#print axioms E107Group434Df99.closed
#print axioms OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.main
#print axioms E107Quadrant2_8f15.closed
