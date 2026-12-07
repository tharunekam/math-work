import TenMeasuredTemplate
import ExactCarrier123b0
import ResidualCase123b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row123b0 : Template := ⟨case123b0,geo123b0,exact123b0,w123_0,15971⟩

theorem row123b0_valid : Valid row123b0 := by
  refine ⟨?_,?_,?_,?_,w123_0_irreducible,?_,exact123b0_verified,?_,?_,case123b0_screen⟩
  · simp only [row123b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row123b0_valid
