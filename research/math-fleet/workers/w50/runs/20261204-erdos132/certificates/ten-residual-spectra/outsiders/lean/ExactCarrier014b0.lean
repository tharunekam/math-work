import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact014b0 : ExactModel :=
  ⟨#[[0,0,0,0],[93,0,0,0],[47,-169,542,-9],[-73,866,-733,12],[111,-659,850,-14],[-9,376,-425,7],[0,93,0,0]],[1,-16,66,-61,1],[],#[]⟩

theorem exact014b0_verified : checked exact014b0 case014b0 geo014b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact014b0_verified
