prelude
import AnchorEquivalence
import GreenOpaqueEndpoint

namespace OMA.GreenP110Opaque

theorem registered : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 :=
  OMA.GreenP110Replay.endpoint_of_closed_state six_anchor_closed

#print axioms OMA.GreenP110Opaque.registered
end OMA.GreenP110Opaque
