import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact062b0 : ExactModel :=
  ⟨#[[0,0,0],[1,0,0],[3,0,0],[6,-5,1],[0,4,-1],[0,1,0]],[-3,9,-6,1],[],#[]⟩

theorem exact062b0_verified : checked exact062b0 case062b0 geo062b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact062b0_verified
