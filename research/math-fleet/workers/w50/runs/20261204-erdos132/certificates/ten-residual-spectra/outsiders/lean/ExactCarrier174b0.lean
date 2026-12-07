import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact174b0 : ExactModel :=
  ⟨#[[0,0],[27,0],[36,0],[18,0],[36,-3],[0,3],[9,0]],[9,-12,1],[((0,2,9),[]),((3,8,9),[]),((4,7,9),[]),((5,6,9),[])],#[((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[],[],[]]),((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[],[],[]]),((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[],[],[]])]⟩

theorem exact174b0_verified : checked exact174b0 case174b0 geo174b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact174b0_verified
