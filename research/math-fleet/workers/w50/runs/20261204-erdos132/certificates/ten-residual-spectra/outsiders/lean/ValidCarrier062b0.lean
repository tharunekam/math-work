import TenMeasuredTemplate
import ExactCarrier062b0
import ResidualCase062b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row062b0 : Template := ⟨case062b0,geo062b0,exact062b0,w62_0,23281⟩

theorem row062b0_valid : Valid row062b0 := by
  refine ⟨?_,?_,?_,?_,w62_0_irreducible,?_,exact062b0_verified,?_,?_,case062b0_screen⟩
  · simp only [row062b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row062b0_valid
