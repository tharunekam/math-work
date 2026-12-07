import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact037b0 : ExactModel :=
  ⟨#[[0,0],[2,0],[-2,4],[0,3],[0,4],[0,1],[0,2]],[4,-8,1],[((0,7,9),[]),((1,2,9),[]),((3,4,9),[]),((5,8,9),[])],#[((0,1,2),#[[0,64,-128],[0,64,-128],[0,64,-128],[128,-320,128],[-128,448,-384],[0,-64,128],[0,192,-384],[0,64,-128],[0,192,-384],[0,64,-128],[0,-64,128],[128,-320,128],[-128,448,-384]]),((0,1,2),#[[0,64,-128],[0,64,-128],[0,64,-128],[0,-64,128],[0,192,-384],[128,-320,128],[-128,448,-384],[0,64,-128],[-128,448,-384],[0,64,-128],[128,-320,128],[0,-64,128],[0,192,-384]]),((0,1,2),#[[0,64,-128],[0,64,-128],[0,64,-128],[0,192,-384],[0,-64,128],[-128,448,-384],[128,-320,128],[0,64,-128],[128,-320,128],[0,64,-128],[-128,448,-384],[0,192,-384],[0,-64,128]])]⟩

theorem exact037b0_verified : checked exact037b0 case037b0 geo037b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact037b0_verified
