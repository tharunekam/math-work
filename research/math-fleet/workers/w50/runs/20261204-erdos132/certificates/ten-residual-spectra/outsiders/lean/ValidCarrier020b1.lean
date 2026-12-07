import TenMeasuredTemplate
import ExactCarrier020b1
import ResidualCase020b1
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row020b1 : Template := ⟨case020b1,geo020b1,exact020b1,w20_1,21686⟩

theorem row020b1_valid : Valid row020b1 := by
  refine ⟨?_,?_,?_,?_,w20_1_irreducible,?_,exact020b1_verified,?_,?_,case020b1_screen⟩
  · simp only [row020b1,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row020b1_valid
