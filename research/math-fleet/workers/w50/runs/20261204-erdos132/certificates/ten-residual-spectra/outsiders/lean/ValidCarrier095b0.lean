import TenMeasuredTemplate
import ExactCarrier095b0
import ResidualCase095b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row095b0 : Template := ⟨case095b0,geo095b0,exact095b0,w95_0,12027⟩

theorem row095b0_valid : Valid row095b0 := by
  refine ⟨?_,?_,?_,?_,w95_0_irreducible,?_,exact095b0_verified,?_,?_,case095b0_screen⟩
  · simp only [row095b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row095b0_valid
