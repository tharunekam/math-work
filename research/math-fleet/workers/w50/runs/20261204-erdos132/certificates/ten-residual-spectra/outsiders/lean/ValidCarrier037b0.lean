import TenMeasuredTemplate
import ExactCarrier037b0
import ResidualCase037b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row037b0 : Template := ⟨case037b0,geo037b0,exact037b0,w37_0,12027⟩

theorem row037b0_valid : Valid row037b0 := by
  refine ⟨?_,?_,?_,?_,w37_0_irreducible,?_,exact037b0_verified,?_,?_,case037b0_screen⟩
  · simp only [row037b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row037b0_valid
