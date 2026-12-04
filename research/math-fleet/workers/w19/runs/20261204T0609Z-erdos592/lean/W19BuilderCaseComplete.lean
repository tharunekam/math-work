/- SPDX-License-Identifier: Apache-2.0
Complete the Builder alternative at the first open exponent omega cubed.
Every strict sequence supports a full-order family of actual spaced plays.
-/
import W19StagedFullType
import W19StagedGraphAlternative

namespace W19BuilderCaseComplete
open Ordinal Set W19OmegaRows W19BuilderSpacedCopy W19OutsideGraph W19InsideFiveCuts
  W19FamilyReduction W19ActualTraceCover W19UnmarkedInsideObstruction W19FullPhysicalFamily
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

theorem woven (g : ℕ → ℕ) (hg : StrictMono g) (floor : ℕ) : Woven g floor :=
  W19StagedGraphAlternative.family (fun _ hs => W19StagedFullType.ordered hs) g hg floor

theorem negative (G : SimpleGraph N) (free : G.CliqueFree 3) :
    ∃ e : N ↪o N,∀ f : ℕ → ℕ,StrictMono f → ∀ floor : ℕ,
      ((game floor).score (edge G (phys e))).outcome f false →
      ∃ I : Set N,G.IsIndepSet I ∧ typeLT I=rank 3 := by
  obtain ⟨e,realize⟩ := independent G free
  exact ⟨e,fun f hf floor lose => realize f floor lose (fun h hh => woven _ (hf.comp hh) _)⟩

def Inside (G : SimpleGraph N) (e : N ↪o N) (H : Set ℕ) (floor : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ H ∧
    RootWin f (Large (markedInside (G.comap (phys e)))) floor ∧
    ∃ t : Trace floor,G.Adj (phys e t.x) (phys e t.y) ∧ t.side=true ∧
      5≤t.leftEvents.count .cut ∧ 4≤t.rightEvents.count .cut

theorem alternative (G : SimpleGraph N) (free : G.CliqueFree 3) :
    ∃ e : N ↪o N,∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,
      (∃ I : Set N,G.IsIndepSet I ∧ typeLT I=rank 3) ∨ Inside G e H floor :=
  W19StagedGraphAlternative.graph (fun _ hs => W19StagedFullType.ordered hs) G free

theorem failure_iff :
    ¬OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
    ∃ G : SimpleGraph N, G.CliqueFree 3 ∧
      (∀ I : Set N,G.IsIndepSet I → typeLT I≠rank 3) ∧
      ∃ e : N ↪o N, ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,Inside G e H floor := by
  have reform : OrdinalCardinalRamsey (rank 3) (rank 3) 3 ↔
      ∀ G : SimpleGraph N,G.CliqueFree 3 → ∃ I : Set N,G.IsIndepSet I ∧ typeLT I=rank 3 := by
    simpa using W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on (rank 3) (rank 3) 3 (level_type 3)
  rw [reform]
  constructor
  · intro missing
    obtain ⟨G,no⟩ := Classical.not_forall.mp missing
    obtain ⟨free,fail⟩ := Classical.not_imp.mp no
    obtain ⟨e,split⟩ := alternative G free
    exact ⟨G,free,fun I hi ht => fail ⟨I,hi,ht⟩,e,fun H inf floor => (split H inf floor).resolve_left fail⟩
  · rintro ⟨G,free,no,_⟩ ramsey
    obtain ⟨I,ind,full⟩ := ramsey G free
    exact no I ind full

end
end W19BuilderCaseComplete
