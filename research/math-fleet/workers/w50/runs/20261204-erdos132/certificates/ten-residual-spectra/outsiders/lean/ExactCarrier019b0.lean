import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact019b0 : ExactModel :=
  ⟨#[[0,0],[40,0],[20,20],[15,5],[5,15],[11,1],[0,40],[1,11]],[1,-18,1],[((0,1,4),[-100]),((0,1,8),[-100]),((0,2,5),[-100]),((0,2,9),[-100]),((0,4,8),[-100]),((0,5,9),[-100]),((1,3,5),[-100]),((1,3,7),[-100]),((1,4,8),[-100]),((1,5,7),[-100]),((2,3,4),[-100]),((2,3,6),[-100]),((2,4,6),[-100]),((2,5,9),[-100]),((3,4,6),[-100]),((3,5,7),[-100]),((6,7,8),[-100]),((6,7,9),[-100]),((6,8,9),[-100]),((7,8,9),[-100])],#[((0,1,2),#[[-163125,-103125,-14375,625],[-163125,-103125,-14375,625],[-163125,-103125,-14375,625],[1468125,928125,129375,-5625],[-978750,-618750,-86250,3750],[-978750,-618750,-86250,3750],[652500,412500,57500,-2500],[652500,412500,57500,-2500],[652500,412500,57500,-2500],[652500,412500,57500,-2500],[163125,103125,14375,-625]])]⟩

theorem exact019b0_verified : checked exact019b0 case019b0 geo019b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact019b0_verified
