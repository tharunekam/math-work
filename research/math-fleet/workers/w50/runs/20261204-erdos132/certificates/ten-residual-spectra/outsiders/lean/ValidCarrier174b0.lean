import TenMeasuredTemplate
import ExactCarrier174b0
import ResidualCase174b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row174b0 : Template := ⟨case174b0,geo174b0,exact174b0,w174_0,1976⟩

theorem row174b0_valid : Valid row174b0 := by
  refine ⟨?_,?_,?_,?_,w174_0_irreducible,?_,exact174b0_verified,?_,?_,case174b0_screen⟩
  · simp only [row174b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row174b0_valid
