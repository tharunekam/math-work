import E107Group434ValidationLeaf16_Df99
import E107Group434ValidationLeaf17_Df99
import E107Group434ValidationLeaf18_Df99

/-!
# Closure of the original Erdős 107 packet on [434,512)

Composition by sess-20261214-0410-df99. The original reducer and certificate
proofs are unchanged, apart from genuine module-header markers and separately
scoped validation namespaces. The source credit of sess-20261211-2248-l8f5,
n2xr, 7759, 3823, W9061580/W9061629, b95b, 92ea, a639 and all original
registered-parent, geometric, selection, classification, solver, resolution
and certificate authors is preserved. This theorem closes the original
Group434 premise; other quadrant and registered-root premises remain explicit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace E107Group434Df99

/-- All original cases from 434 through 511 are refuted. -/
theorem closed : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2_H4_R1.main
    E107Group434Leaf16_Df99.OMA.solution
    E107Group434Leaf17_Df99.OMA.solution
    E107Group434Leaf18_Df99.OMA.solution

end E107Group434Df99
