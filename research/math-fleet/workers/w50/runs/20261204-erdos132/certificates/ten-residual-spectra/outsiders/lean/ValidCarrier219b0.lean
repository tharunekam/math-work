import TenMeasuredTemplate
import ExactCarrier219b0
import ResidualCase219b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row219b0 : Template := ⟨case219b0,geo219b0,exact219b0,w219_0,1762⟩

theorem row219b0_valid : Valid row219b0 := by
  refine ⟨?_,?_,?_,?_,w219_0_irreducible,?_,exact219b0_verified,?_,?_,case219b0_screen⟩
  · simp only [row219b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row219b0_valid
