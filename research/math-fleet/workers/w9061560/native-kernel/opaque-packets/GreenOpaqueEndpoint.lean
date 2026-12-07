prelude
import GreenOpaqueH1
import GreenOpaqueH2
import GreenOpaqueH3
import GreenOpaqueH4

namespace OMA.GreenP110Opaque
open OMA.W315FirstRed

theorem six_anchor_closed : ClosedState 218 (0x5000000000000000000000000000, 0x2000000000000000000000000002082000000000000000000000000) :=
  (br 56 OMA.GreenP110Opaque.H1.seed0
(br 58 OMA.GreenP110Opaque.H2.seed0
(br 60 OMA.GreenP110Opaque.H1.seed1
(br 62 OMA.GreenP110Opaque.H2.seed1
(br 64 OMA.GreenP110Opaque.H3.seed0
(br 66 OMA.GreenP110Opaque.H4.seed0
(br 68 OMA.GreenP110Opaque.H3.seed1
(br 70 OMA.GreenP110Opaque.H4.seed1
(br 72 OMA.GreenP110Opaque.H4.seed2
(br 74 OMA.GreenP110Opaque.H3.seed2
(br 76 OMA.GreenP110Opaque.H4.seed3
(br 78 OMA.GreenP110Opaque.H3.seed3
(br 80 OMA.GreenP110Opaque.H3.seed4
(br 82 OMA.GreenP110Opaque.H3.seed5
OMA.GreenP110Opaque.H3.seed6))))))))))))))

#print axioms OMA.GreenP110Opaque.six_anchor_closed
end OMA.GreenP110Opaque
