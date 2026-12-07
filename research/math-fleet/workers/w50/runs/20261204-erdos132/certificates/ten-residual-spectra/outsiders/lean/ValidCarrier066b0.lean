import TenMeasuredTemplate
import ExactCarrier066b0
import ResidualCase066b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row066b0 : Template := ⟨case066b0,geo066b0,exact066b0,w66_0,7039⟩

theorem row066b0_valid : Valid row066b0 := by
  refine ⟨?_,?_,?_,?_,w66_0_irreducible,?_,exact066b0_verified,?_,?_,case066b0_screen⟩
  · simp only [row066b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row066b0_valid
