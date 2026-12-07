import TenMeasuredTemplate
import ExactCarrier226b0
import ResidualCase226b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row226b0 : Template := ⟨case226b0,geo226b0,exact226b0,w226_0,13995⟩

theorem row226b0_valid : Valid row226b0 := by
  refine ⟨?_,?_,?_,?_,w226_0_irreducible,?_,exact226b0_verified,?_,?_,case226b0_screen⟩
  · simp only [row226b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row226b0_valid
