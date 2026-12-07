import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact068b0 : ExactModel :=
  ⟨#[[0,0],[64,0],[32,0],[16,0],[48,0],[64,-4],[0,4]],[16,-16,1],[],#[((0,1,2),#[[],[],[],[],[],[],[],[],[],[],[],[],[]]),((0,1,2),#[[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[4194304],[-12582912],[-4194304],[4194304],[-12582912]]),((0,1,2),#[[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[-4194304],[-12582912],[4194304],[-4194304],[-12582912],[4194304]])]⟩

theorem exact068b0_verified : checked exact068b0 case068b0 geo068b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact068b0_verified
