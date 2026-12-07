import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact226b0 : ExactModel :=
  ⟨#[[0,0],[1,0],[4,0],[3,0],[4,-1],[2,0],[0,1]],[1,-4,1],[((0,2,9),[]),((1,3,9),[]),((4,7,9),[]),((5,8,9),[])],#[((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[],[],[]]),((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[],[],[]]),((0,1,2),#[[-48],[-48],[-48],[-48],[],[],[-144],[-96],[-96],[-48],[-48],[-48],[48]])]⟩

theorem exact226b0_verified : checked exact226b0 case226b0 geo226b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact226b0_verified
