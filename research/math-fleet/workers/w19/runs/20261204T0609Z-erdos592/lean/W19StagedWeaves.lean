/- SPDX-License-Identifier: Apache-2.0
Every unequal-arity pair in the same concrete staged family has a physical
weave preserving both endpoints, at every positive finite height.
-/
import W19FirstStageOrder
import W19StagePairs
import W19StagedConeBudget

namespace W19StagedWeaves
open W19PhysicalStages W19CursorTransfer W19ControlShape W19MarkedCuts W19WeaveTokens
  W19SparseBuilderLoss Erdos591Proof
noncomputable section

theorem minimum {d : ℕ} {g : ℕ → ℕ} {x : Value (d+1)} (hx : x∈staged d g) :
    ∃ i, (HeightTwoGame.stageTable g (script (root d)) i).slot i=.inl x ∧
      ∀ k < i, (HeightTwoGame.stageTable g (script (root d)) k).slot k≠.inl x := by
  classical
  change ∃ i, (HeightTwoGame.stageTable g (script (root d)) i).slot i=.inl x at hx
  exact ⟨Nat.find hx,Nat.find_spec hx,fun _ hk => Nat.find_min hx hk⟩

theorem physical {d : ℕ} {g : ℕ → ℕ} (hg : StrictMono g) {x y : Value (d+1)}
    (hx : x∈staged d g) (hy : y∈staged d g) (lt : x.len<y.len) :
    ∃ l r s side,Reads (root d) l x ∧ Reads (root d) r y ∧ Weave true l r s side ∧
      (0::s.filterMap Event.number).Pairwise (·<·) ∧ Spaced g [] s := by
  obtain ⟨i,done,minx⟩ := minimum hx
  obtain ⟨j,done',miny⟩ := minimum hy
  exact W19StagePairs.pair d g hg done done' minx miny
    (W19FirstStageOrder.orderedRoots d g hg done done' minx miny lt)

theorem woven {g : ℕ → ℕ} (hg : StrictMono g) (ordered : W19StagedConeBudget.Ordered g) :
    W19FullPhysicalFamily.Woven g 0 :=
  ⟨staged 2 g,W19StagedConeBudget.full hg ordered,fun _ hx _ hy lt => physical hg hx hy lt⟩

end
end W19StagedWeaves
