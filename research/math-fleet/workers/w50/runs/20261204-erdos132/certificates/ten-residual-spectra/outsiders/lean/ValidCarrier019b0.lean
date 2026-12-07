import TenMeasuredTemplate
import ExactCarrier019b0
import ResidualCase019b0
import TenBranchFields

namespace Erdos132.TenMeasuredCarriers
open Erdos132.TenResidualExtensions
open Erdos132.ResidualScreen
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenBranchFields
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def row019b0 : Template := ⟨case019b0,geo019b0,exact019b0,w19_0,3362⟩

theorem row019b0_valid : Valid row019b0 := by
  refine ⟨?_,?_,?_,?_,w19_0_irreducible,?_,exact019b0_verified,?_,?_,case019b0_screen⟩
  · simp only [row019b0,models,List.mem_cons,List.mem_singleton]
    tauto
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.row019b0_valid
