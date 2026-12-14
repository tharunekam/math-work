import E107Quadrant1Close8f15

/-!
Exact input, output, expanded range, and named-axiom contracts for the
first-quadrant assembly. Session sess-20261214-0409-8f15.
-/

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2.H1 :=
  E107Group0Df99.closed

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2.H2 :=
  E107Group163_82f0.closed

example : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H1 :=
  E107Quadrant1_8f15.closed

example : ∀ i : Nat, i < 256 → E107Copy91.Refuted i :=
  E107Quadrant1_8f15.closed

#check OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2.main
#print axioms OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2.main
#check E107Group0Df99.closed
#print axioms E107Group0Df99.closed
#check E107Group163_82f0.closed
#print axioms E107Group163_82f0.closed
#check E107Quadrant1_8f15.closed
#print axioms E107Quadrant1_8f15.closed
