import TenMeasuredTemplate
import ExactCarrier068b0
import ResidualCase068b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row068b0 : Template := ⟨case068b0,geo068b0,exact068b0,w68_0,15971⟩

theorem row068b0_valid : Valid row068b0 := by
  refine ⟨?_,?_,?_,?_,w68_0_irreducible,?_,exact068b0_verified,?_,?_,case068b0_screen⟩
  · simp only [row068b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row068b0_valid
