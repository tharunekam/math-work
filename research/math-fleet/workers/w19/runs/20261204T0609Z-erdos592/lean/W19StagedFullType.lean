/- SPDX-License-Identifier: Apache-2.0
The actual completed height-three stageTable slots attain the full type.
This joins the concrete frontier bounds with the two-read order theorem.
-/
import W19StageSiblingReads
import W19PostCutTranscript
namespace W19StagedFullType
open Ordinal Set W19StagedConeBudget W19StageSiblingReads W19OmegaRows W19PhysicalStages W19OutsideOrdinal
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

theorem ordered {g : ℕ → ℕ} (hg : StrictMono g) : Ordered g := by
  intro i F live ends j k lt x hx y hy
  obtain ⟨v,w,rfl,rfl,_,_,_,_,_,ab,rd,rd'⟩ := paired hg live ends lt hx hy
  exact W19PostCutTranscript.physicalOrderAfterCut 2 ab rd rd'

theorem full_type {g : ℕ → ℕ} (hg : StrictMono g) :
    typeLT ((valueEquiv 3) '' staged 2 g)=rank 3 :=
  full hg (ordered hg)

end
end W19StagedFullType
