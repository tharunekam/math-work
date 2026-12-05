import H1Assembly
import H1Cell04

namespace W113Vega13

theorem h1_of_cells00_and08
    (h0 : ChildRouter.SolvesCell 0) (h8 : ChildRouter.SolvesCell 8) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 :=
  h1_of_three_remaining h0 C04.solved h8

end W113Vega13

#print axioms W113Vega13.h1_of_cells00_and08
