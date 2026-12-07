import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact123b0 : ExactModel :=
  ⟨#[[0,0],[64,0],[64,-4],[0,4],[32,0],[48,0],[16,0]],[16,-16,1],[],#[((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[],[],[]]),((0,1,2),#[[0,-1048576,65536],[0,-1048576,65536],[0,-1048576,65536],[0,-1048576,65536],[0,-3145728,458752,-16384],[0,1048576,-327680,16384],[0,1048576,-327680,16384],[0,-3145728,458752,-16384],[0,-3145728,196608],[0,-3145728,196608],[0,-1048576,65536],[0,1048576,-65536],[0,1048576,-65536]]),((0,1,2),#[[0,-1048576,65536],[0,-1048576,65536],[0,-1048576,65536],[0,-1048576,65536],[0,-3145728,458752,-16384],[0,1048576,-327680,16384],[0,1048576,-327680,16384],[0,-3145728,458752,-16384],[0,-3145728,196608],[0,-3145728,196608],[0,-1048576,65536],[0,1048576,-65536],[0,1048576,-65536]])]⟩

theorem exact123b0_verified : checked exact123b0 case123b0 geo123b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact123b0_verified
