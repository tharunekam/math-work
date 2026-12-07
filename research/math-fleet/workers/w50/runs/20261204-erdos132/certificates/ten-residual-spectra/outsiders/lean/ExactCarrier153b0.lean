import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact153b0 : ExactModel :=
  ⟨#[[0,0],[8,0],[16,-2],[0,2],[12,0],[4,0],[16,0]],[4,-8,1],[],#[((0,1,2),#[[-1792,-256,64],[-1792,-256,64],[-1792,-256,64],[5376,768,-192],[0,896,128,-32],[1792,256,-64],[1792,256,-64],[3584,-384,-256,32],[7168,128,-384,32],[-3584,384,256,-32],[1792,256,-64],[5376,768,-192],[5376,768,-192]]),((0,1,2),#[[-7168,-1024,256],[-7168,-1024,256],[-7168,-1024,256],[7168,1024,-256],[-3584,1280,384,-64],[],[],[3584,-1280,-384,64],[10752,-256,-640,64],[-10752,256,640,-64],[],[7168,1024,-256],[7168,1024,-256]]),((0,1,2),#[[-7168,-1024,256],[-7168,-1024,256],[-7168,-1024,256],[7168,1024,-256],[-3584,1280,384,-64],[],[],[3584,-1280,-384,64],[10752,-256,-640,64],[-10752,256,640,-64],[],[7168,1024,-256],[7168,1024,-256]])]⟩

theorem exact153b0_verified : checked exact153b0 case153b0 geo153b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact153b0_verified
