import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-! Exact target and introduction order for the finite H3 certificate. -/
namespace W9061567

abbrev Target : Prop := OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3

/-- The named eight pins in the order of the canonical H3 hypotheses. -/
def pins : List (Nat × Nat × Nat × Bool) :=
  [(6,7,8,true), (7,8,9,true), (5,6,7,false), (8,9,10,false),
   (2,3,4,false), (11,12,13,true), (7,8,10,false), (4,5,6,true)]

end W9061567
