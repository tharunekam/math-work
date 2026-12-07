import TenMeasuredTemplate
import ExactCarrier025b0
import ResidualCase025b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row025b0 : Template := ⟨case025b0,geo025b0,exact025b0,w25_0,7039⟩

theorem row025b0_valid : Valid row025b0 := by
  refine ⟨?_,?_,?_,?_,w25_0_irreducible,?_,exact025b0_verified,?_,?_,case025b0_screen⟩
  · simp only [row025b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row025b0_valid
