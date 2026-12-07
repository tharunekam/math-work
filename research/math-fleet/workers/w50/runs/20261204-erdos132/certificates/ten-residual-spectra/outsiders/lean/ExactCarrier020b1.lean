import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact020b1 : ExactModel :=
  ⟨#[[0,0],[20,0],[15,-1],[5,5],[5,9],[0,4],[5,1],[-5,15]],[5,-10,1],[],#[((0,1,2),#[[-9375,-18125,-8125,625],[-9375,-18125,-8125,625],[-9375,-18125,-8125,625],[-46875,-90625,-40625,3125],[37500,72500,32500,-2500],[37500,72500,32500,-2500],[46875,90625,40625,-3125],[46875,90625,40625,-3125],[],[],[9375,18125,8125,-625]])]⟩

theorem exact020b1_verified : checked exact020b1 case020b1 geo020b1=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact020b1_verified
