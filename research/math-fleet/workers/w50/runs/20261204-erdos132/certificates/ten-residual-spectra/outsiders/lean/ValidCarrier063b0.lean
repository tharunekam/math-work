import TenMeasuredTemplate
import ExactCarrier063b0
import ResidualCase063b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row063b0 : Template := ⟨case063b0,geo063b0,exact063b0,w63_0,21691⟩

theorem row063b0_valid : Valid row063b0 := by
  refine ⟨?_,?_,?_,?_,w63_0_irreducible,?_,exact063b0_verified,?_,?_,case063b0_screen⟩
  · simp only [row063b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row063b0_valid
