import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact004b0 : ExactModel :=
  ⟨#[[0,0,0,0],[122,0,0,0],[56,-804,478,-20],[18,613,-269,11],[33,463,-239,10],[-20,2030,-1016,42],[0,122,0,0]],[1,-86,91,-26,1],[],#[]⟩

theorem exact004b0_verified : checked exact004b0 case004b0 geo004b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact004b0_verified
