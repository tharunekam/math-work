import TenMeasuredTemplate
import ExactCarrier020b0
import ResidualCase020b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row020b0 : Template := ⟨case020b0,geo020b0,exact020b0,w20_0,12527⟩

theorem row020b0_valid : Valid row020b0 := by
  refine ⟨?_,?_,?_,?_,w20_0_irreducible,?_,exact020b0_verified,?_,?_,case020b0_screen⟩
  · simp only [row020b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row020b0_valid
