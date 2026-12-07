import TenMeasuredTemplate
import ExactCarrier014b0
import ResidualCase014b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row014b0 : Template := ⟨case014b0,geo014b0,exact014b0,w14_0,3249⟩

theorem row014b0_valid : Valid row014b0 := by
  refine ⟨?_,?_,?_,?_,w14_0_irreducible,?_,exact014b0_verified,?_,?_,case014b0_screen⟩
  · simp only [row014b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row014b0_valid
