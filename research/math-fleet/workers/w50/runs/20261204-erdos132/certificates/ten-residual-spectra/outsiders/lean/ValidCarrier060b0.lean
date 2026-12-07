import TenMeasuredTemplate
import ExactCarrier060b0
import ResidualCase060b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row060b0 : Template := ⟨case060b0,geo060b0,exact060b0,w60_0,15971⟩

theorem row060b0_valid : Valid row060b0 := by
  refine ⟨?_,?_,?_,?_,w60_0_irreducible,?_,exact060b0_verified,?_,?_,case060b0_screen⟩
  · simp only [row060b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row060b0_valid
