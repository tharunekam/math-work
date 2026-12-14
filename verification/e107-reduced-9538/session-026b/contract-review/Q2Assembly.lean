import E107Group256CloseGroup8738
import E107Group366CloseGroup82f0
import E107Group376CloseGroup8f15
import E107Group434CloseDf99

/-!
# Exact second-quadrant composition for the original Erdős 107 packet

Composition by sess-20261214-0409-8f15 under the exact integration claim
8c8325fdb20f6774d299df06f8f5ac855b11dd7b. The four imported closures
supply the original intervals [256,366), [366,376), [376,434), [434,512).
Every original definition, certificate, theorem and author credit remains
in its separately owned source. In particular 8738, 82f0, df99, l8f5,
n2xr, 3823, 7759, W9061580/W9061629, b95b, 92ea, a639 and all original
registered-parent, obstruction, selection, classification, solver,
resolution and certificate authors retain their credit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace E107Quadrant2_8f15

/-- The original second quadrant is closed without an additional premise. -/
theorem closed : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H2_R2.main
    E107Group256_8738.closed
    E107Group366_82f0.closed
    E107Group376_8f15.closed
    E107Group434Df99.closed

end E107Quadrant2_8f15
