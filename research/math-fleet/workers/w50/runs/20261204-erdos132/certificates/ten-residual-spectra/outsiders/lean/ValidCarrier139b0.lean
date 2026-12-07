import TenMeasuredTemplate
import ExactCarrier139b0
import ResidualCase139b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row139b0 : Template := ⟨case139b0,geo139b0,exact139b0,w139_0,5983⟩

theorem row139b0_valid : Valid row139b0 := by
  refine ⟨?_,?_,?_,?_,w139_0_irreducible,?_,exact139b0_verified,?_,?_,case139b0_screen⟩
  · simp only [row139b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row139b0_valid
