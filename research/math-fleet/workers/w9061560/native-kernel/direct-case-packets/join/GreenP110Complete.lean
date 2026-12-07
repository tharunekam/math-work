prelude
import GreenP110Endpoint
import H3GeometricJoin
import GreenP110H1Closed
import GreenP110H2Closed
import GreenP110H4Closed

namespace OMA.GreenP110Whole

theorem complete : OMA.GreenP110NativeParent.H4 :=
  OMA.GreenP110Cases.main
    OMA.GreenP110Checked.case1_verified
    OMA.GreenP110Checked.case2_verified
    OMA.GreenP110Replay.H3_from_geometry
    OMA.GreenP110Checked.case4_verified

end OMA.GreenP110Whole

#print axioms OMA.GreenP110Whole.complete
