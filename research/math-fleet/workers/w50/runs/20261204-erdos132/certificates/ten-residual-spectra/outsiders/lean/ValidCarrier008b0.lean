import TenMeasuredTemplate
import ExactCarrier008b0
import ResidualCase008b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row008b0 : Template := ⟨case008b0,geo008b0,exact008b0,w8_0,21691⟩

theorem row008b0_valid : Valid row008b0 := by
  refine ⟨?_,?_,?_,?_,w8_0_irreducible,?_,exact008b0_verified,?_,?_,case008b0_screen⟩
  · simp only [row008b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row008b0_valid
