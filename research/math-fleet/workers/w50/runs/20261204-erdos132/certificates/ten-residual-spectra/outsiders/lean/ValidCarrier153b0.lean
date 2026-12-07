import TenMeasuredTemplate
import ExactCarrier153b0
import ResidualCase153b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row153b0 : Template := ⟨case153b0,geo153b0,exact153b0,w153_0,12027⟩

theorem row153b0_valid : Valid row153b0 := by
  refine ⟨?_,?_,?_,?_,w153_0_irreducible,?_,exact153b0_verified,?_,?_,case153b0_screen⟩
  · simp only [row153b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row153b0_valid
