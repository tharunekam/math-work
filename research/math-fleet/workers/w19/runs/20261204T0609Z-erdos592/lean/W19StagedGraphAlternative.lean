/- SPDX-License-Identifier: Apache-2.0
Link the chronological staged family and the normalized graph on the same
physical vertices. The remaining order hypothesis concerns only physical
siblings of a single parsed stage. The inside win retains its complete
mark-count records and is realized on the prescribed infinite reservoir.
-/
import W19StagedWeaves
import W19WovenFloor
import W19ReducedRootDichotomy

namespace W19StagedGraphAlternative
open Ordinal Set W19OmegaRows W19OutsideOrdinal W19OutsideGraph W19BuilderSpacedCopy
  W19InsideFiveCuts W19FamilyReduction W19ActualTraceCover W19UnmarkedInsideObstruction
noncomputable section
local instance : LinearOrder N := levelOrder 3
local instance : WellFoundedLT N := levelWF 3

theorem family (ordered : ∀ g : ℕ → ℕ,StrictMono g → W19StagedConeBudget.Ordered g)
    (g : ℕ → ℕ) (hg : StrictMono g) (floor : ℕ) : W19FullPhysicalFamily.Woven g floor := by
  let h (n : ℕ) := n+(floor+1)
  have hh : StrictMono h := fun _ _ hab => Nat.add_lt_add_right hab _
  exact W19WovenFloor.lift hg floor (W19StagedWeaves.woven (hg.comp hh) (ordered (g∘h) (hg.comp hh)))

theorem graph (ordered : ∀ g : ℕ → ℕ,StrictMono g → W19StagedConeBudget.Ordered g)
    (G : SimpleGraph N) (free : G.CliqueFree 3) :
    ∃ e : N ↪o N,∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,
      (∃ I : Set N,G.IsIndepSet I ∧ typeLT I=rank 3) ∨
      ∃ f : ℕ → ℕ,StrictMono f ∧ Set.range f⊆H ∧
        RootWin f (Large (markedInside (G.comap (phys e)))) floor ∧
        ∃ t : Trace floor,G.Adj (phys e t.x) (phys e t.y) ∧ t.side=true ∧
          5≤t.leftEvents.count .cut ∧ 4≤t.rightEvents.count .cut := by
  obtain ⟨e,neg⟩ := W19FullPhysicalFamily.independent G free
  refine ⟨e,?_⟩
  intro H inf floor
  let v : V ↪ N := (valueEquiv 3).toEmbedding.trans e.toEmbedding
  have fc : (G.comap (phys e)).CliqueFree 3 :=
    free.comap (SimpleGraph.Embedding.comap v G).isContained
  obtain ⟨f,hf,inside,lose|⟨wins,t,adj,side,n,m⟩⟩ :=
    W19ReducedRootDichotomy.heightThree (G.comap (phys e)) fc H inf floor
  · have eq : edge (G.comap (phys e)) id=edge G (phys e) := by
      funext z
      rcases z with _|⟨x,y,b⟩ <;> rfl
    exact Or.inl (neg f floor (eq ▸ lose) (fun h hh => family ordered _ (hf.comp hh) floor))
  · exact Or.inr ⟨f,hf,inside,wins,t,adj,side,n,m⟩

end
end W19StagedGraphAlternative
