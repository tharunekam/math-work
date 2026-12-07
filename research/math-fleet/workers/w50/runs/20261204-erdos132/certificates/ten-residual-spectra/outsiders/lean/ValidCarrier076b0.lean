import TenMeasuredTemplate
import ExactCarrier076b0
import ResidualCase076b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row076b0 : Template := ⟨case076b0,geo076b0,exact076b0,w76_0,3138⟩

theorem row076b0_valid : Valid row076b0 := by
  refine ⟨?_,?_,?_,?_,w76_0_irreducible,?_,exact076b0_verified,?_,?_,case076b0_screen⟩
  · simp only [row076b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row076b0_valid
