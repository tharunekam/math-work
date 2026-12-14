import E107Group0ValidationLeaf00_82f0
import E107Group0ValidationLeaf01_82f0
import E107Group0ValidationLeaf02_82f0

/-!
# Closure of the original Erdős 107 packet on [0,163)

Composition by sess-20261214-0410-df99. The original reducer and certificate
proofs are unchanged, apart from the documented reducer module-header marker.
The frozen leaf namespaces and source credit of sess-20261211-2255-82f0,
sess-20261211-2248-l8f5, n2xr, 7759, W9061580/W9061629 and all original
geometric, selection, classification, solver, resolution and semantic-bridge
authors are preserved. This theorem closes only the original Group0 premise;
it does not claim the other groups or the full registered problem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace E107Group0Df99

/-- All original cases from zero through 162 are refuted. -/
theorem closed : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H1_R2_H1_R1.main
    E107Group0Leaf00_82f0.OMA.solution
    E107Group0Leaf01_82f0.OMA.solution
    E107Group0Leaf02_82f0.OMA.solution

end E107Group0Df99
