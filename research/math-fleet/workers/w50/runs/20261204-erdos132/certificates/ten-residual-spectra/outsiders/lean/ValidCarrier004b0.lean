import TenMeasuredTemplate
import ExactCarrier004b0
import ResidualCase004b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row004b0 : Template := ⟨case004b0,geo004b0,exact004b0,w4_0,12038⟩

theorem row004b0_valid : Valid row004b0 := by
  refine ⟨?_,?_,?_,?_,w4_0_irreducible,?_,exact004b0_verified,?_,?_,case004b0_screen⟩
  · simp only [row004b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row004b0_valid
