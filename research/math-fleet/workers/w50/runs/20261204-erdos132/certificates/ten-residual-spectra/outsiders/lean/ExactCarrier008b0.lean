import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact008b0 : ExactModel :=
  ⟨#[[0,0],[20,0],[-20,4],[-20,5],[20,-1],[0,1],[0,4]],[80,-20,1],[((1,4,9),[]),((2,3,9),[]),((5,7,9),[]),((6,8,9),[])],#[((0,1,2),#[[-800000,440000,-70000,2500],[-800000,440000,-70000,2500],[-800000,440000,-70000,2500],[800000,-440000,70000,-2500],[800000,-440000,70000,-2500],[1200000,-660000,105000,-3750],[1200000,-660000,105000,-3750],[-1200000,660000,-105000,3750],[-1200000,660000,-105000,3750],[],[800000,-440000,70000,-2500]])]⟩

theorem exact008b0_verified : checked exact008b0 case008b0 geo008b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact008b0_verified
