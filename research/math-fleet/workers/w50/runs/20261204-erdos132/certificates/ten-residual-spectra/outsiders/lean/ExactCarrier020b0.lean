import ResidualCarrierIdentities
import ResidualGeometries

namespace Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def exact020b0 : ExactModel :=
  ⟨#[[0,0],[30,0],[-35,11],[-5,5],[5,1],[0,6],[-45,15],[-10,4]],[55,-20,1],[],#[((0,1,2),#[[-15625,31875,-16875,625],[-15625,31875,-16875,625],[-15625,31875,-16875,625],[109375,-223125,118125,-4375],[62500,-127500,67500,-2500],[62500,-127500,67500,-2500],[-46875,95625,-50625,1875],[-46875,95625,-50625,1875],[31250,-63750,33750,-1250],[31250,-63750,33750,-1250],[15625,-31875,16875,-625]])]⟩

theorem exact020b0_verified : checked exact020b0 case020b0 geo020b0=true := by decide +kernel

end Erdos132.ResidualCarrierIdentities
#print axioms Erdos132.ResidualCarrierIdentities.exact020b0_verified
