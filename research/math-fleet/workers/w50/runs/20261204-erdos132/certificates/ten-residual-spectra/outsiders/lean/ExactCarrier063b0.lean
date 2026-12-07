import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact063b0 : ExactModel :=
  ⟨#[[0,0],[64,0],[80,-4],[-16,4],[64,-4],[0,4],[16,0]],[80,-20,1],[],#[((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[]])]⟩

theorem exact063b0_verified : checked exact063b0 case063b0 geo063b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact063b0_verified
