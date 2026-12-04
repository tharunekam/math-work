/- SPDX-License-Identifier: Apache-2.0
All six/five physical positive record pairs are covered. The actual
height-three countergraph therefore forces seven left cuts and six right
cuts, with every numerical move on the same winning subsequence.
-/
import W19SixTableAnalysis
import W19SixResidualLookup
import W19SevenCutLift
namespace W19SevenCutCountergraph
open Ordinal Set W19OmegaRows W19BuilderSpacedCopy
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

theorem certificates : W19SevenCutCover.Certificates := by
  intro l r hl hr nl nr
  exact W19SixTableAnalysis.entry_of_split hl hr nl nr W19SixResidualLookup.found

theorem failure_iff :
    ¬OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
    ∃ G : SimpleGraph N, G.CliqueFree 3 ∧
      (∀ I : Set N,G.IsIndepSet I → typeLT I≠rank 3) ∧
      ∃ e : N ↪o N,∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,W19SevenCutLift.Inside G e H floor :=
  W19SevenCutLift.failure_iff certificates
end
end W19SevenCutCountergraph
