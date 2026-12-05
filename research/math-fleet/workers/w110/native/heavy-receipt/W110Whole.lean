import W110Child1
import W110Child2
import W110Child3
import W110Child4

namespace W110Vega13
theorem pentagonHeavy : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H2 :=
  OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.main
    W110Child1.OMA.solution W110Child2.OMA.solution W110Child3.OMA.solution W110Child4.OMA.solution

theorem parent_of_pentagonLight (h : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1) : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.H1 :=
  OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.main h pentagonHeavy
end W110Vega13

#print axioms W110Vega13.pentagonHeavy
#print axioms W110Vega13.parent_of_pentagonLight
