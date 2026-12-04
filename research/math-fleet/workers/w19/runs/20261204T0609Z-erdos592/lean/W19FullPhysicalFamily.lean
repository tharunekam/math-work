/- SPDX-License-Identifier: Apache-2.0
A common full-order family of physical reads and correctly spaced
weaves gives the full independent ordinal copy in the Builder branch.
-/
import W19BuilderSpacedCopy
import W19SpacedPhysicalLoss
namespace W19FullPhysicalFamily
open Ordinal Set W19OmegaRows W19OutsideOrdinal W19ControlShape W19CursorTransfer
  W19PlainFinish W19WeaveTokens W19SparseBuilderLoss W19MarkedCuts W19OutsideGraph W19BuilderSpacedCopy
noncomputable section
local instance : LinearOrder (Nest ℕ 3) := levelOrder 3
local instance : WellFoundedLT (Nest ℕ 3) := levelWF 3

def Woven (g : ℕ→ℕ) (floor : ℕ) :=
  ∃ S : Set V, typeLT ((valueEquiv 3) '' S)=rank 3 ∧
    ∀ x∈S,∀ y∈S,x.len<y.len → ∃ l r s side,
      Reads (root 2) l x ∧ Reads (root 2) r y ∧ Weave true l r s side ∧
      (floor::s.filterMap Event.number).Pairwise (·<·) ∧ Spaced g [] s

theorem toFamily {g : ℕ→ℕ} {floor : ℕ} (w : Woven g floor) : Family g floor := by
  obtain ⟨S,full,all⟩ := w
  refine ⟨S,full,?_⟩
  intro x hx y hy lt
  obtain ⟨l,r,s,b,hl,hr,hw,clock,sparse⟩ := all x hx y hy lt
  exact ⟨s,b,W19SpacedPhysicalLoss.playback hl hr hw floor clock,sparse⟩

theorem independent (G : SimpleGraph N) (free : G.CliqueFree 3) :
    ∃ e : N ↪o N, ∀ (f : ℕ→ℕ) (floor : ℕ),
      ((game floor).score (edge G (phys e))).outcome f false →
      (∀ h : ℕ→ℕ,StrictMono h → Woven (f∘h) floor) →
      ∃ I : Set N,G.IsIndepSet I ∧ typeLT I=rank 3 := by
  obtain ⟨e,_,assemble⟩ := normalized G free
  exact ⟨e,fun f floor lose all => assemble f floor lose (fun h hh => toFamily (all h hh))⟩
end
end W19FullPhysicalFamily
