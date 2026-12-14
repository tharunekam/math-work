import E107Group512CloseGroup8738
import E107Group657CloseDf99
import E107Group716CloseGroup8f15

/-!
# Exact third-quadrant composition for the original Erdős 107 packet

Session sess-20261214-0558-5a57.

The imported closures supply the original adjacent intervals [512,657),
[657,716), and [716,768) to the unchanged third-quadrant reducer.
The conclusion is the original root reduction's H3, without additional
hypotheses. All original geometric, obstruction, selection, classification,
solver, resolution, and certificate authors retain their credit, including
W9061580/W9061629, b95b, 92ea, a639, 3823, 7759, l8f5, n2xr, and 82f0.
The current Root repair and the three subgroup closures retain the
respective contributions and ownership of 8f15, 8738, and df99.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace E107Quadrant3_5a57

/-- The original third quadrant is closed by its three exact interval proofs. -/
theorem closed :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.main
    E107Group512_8738.closed
    E107Group657Df99.closed
    E107Group716_8f15.closed

end E107Quadrant3_5a57
