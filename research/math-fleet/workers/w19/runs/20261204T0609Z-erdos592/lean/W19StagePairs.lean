/- SPDX-License-Identifier: Apache-2.0
Adapted from @aliuyar1234's accepted Erdős 591 proof, upstream
618a8ba165fb9d0097808c5bf546444d1790f289, lines 4377–4390 and
4568–4618. Run-end pruning now takes an arbitrary physical root and
preserves both specified endpoints of the minimum-stage branches.
-/
import W19PhysicalStageChain
import W19StageLeafPrune
namespace W19StagePairs
open Erdos591Proof HeightTwoGame W19PhysicalStages W19CursorTransfer
theorem branchTimes {A : Type} (g : ℕ → ℕ) (p : HeightTwoGame.Script A) (i : ℕ) :
    branchTrace g p i = (slotTimes i).flatMap (fun t => (stageBatch g p t).events) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [branchTrace,slotTimes]
    | succ t =>
      rw [slotTimes,branchTrace,ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le t))]
      simp

theorem stageRange {A : Type} (g : ℕ → ℕ) (p : HeightTwoGame.Script A) (i : ℕ) :
    stageTrace g p i = (List.range i).flatMap (fun t => (stageBatch g p t).events) := by
  induction i with
  | zero => rfl
  | succ t ih => simp [stageTrace,ih,List.range_succ]

theorem pair (d : ℕ) (g : ℕ→ℕ) (hg : StrictMono g) {i j : ℕ} {x y : Value (d+1)}
    (hi : (stageTable g (script (W19ControlShape.root d)) i).slot i=.inl x)
    (hj : (stageTable g (script (W19ControlShape.root d)) j).slot j=.inl y)
    (mini : ∀ k < i,(stageTable g (script (W19ControlShape.root d)) k).slot k≠.inl x)
    (minj : ∀ k < j,(stageTable g (script (W19ControlShape.root d)) k).slot k≠.inl y)
    (hab : firstStage i<firstStage j) :
    ∃ l r s side, W19MarkedCuts.Reads (W19ControlShape.root d) l x ∧
      W19MarkedCuts.Reads (W19ControlShape.root d) r y ∧ W19WeaveTokens.Weave true l r s side ∧
      (0::s.filterMap W19MarkedCuts.Event.number).Pairwise (·<·) ∧ W19SparseBuilderLoss.Spaced g [] s := by
  have hl := W19PhysicalStageChain.chain d g hg i x hi mini
  have hr := W19PhysicalStageChain.chain d g hg j y hj minj
  have dis (n : ℕ) (hn : n ∈ slotTimes i) (hm : n ∈ slotTimes j) :=
    hab.ne ((sameFirstStage hn).symm.trans (sameFirstStage hm))
  obtain ⟨_,l,he⟩ := firstStageSpec (i := i) (by rintro e; rw [e] at hi; cases hi)
  obtain ⟨_,r,hf⟩ := firstStageSpec (i := j) (by rintro e; rw [e] at hj; cases hj)
  rw [he] at hl dis
  rw [hf] at hr dis
  let ev (t : ℕ) := (stageBatch g (script (W19ControlShape.root d)) t).events
  obtain ⟨M⟩ := mergeStages ev _ _ l r hl hr dis hab
  let rs := M.first :: M.second :: M.rest
  let cap := max i j
  have htime : M.times.Sublist (List.range cap) := by
    apply List.sublist_of_subperm_of_pairwise _ M.ordered List.pairwise_lt_range
    apply List.subperm_of_subset M.ordered.nodup
    intro n hn
    have ht := M.member n hn
    rw [← he,← hf] at ht
    exact List.mem_range.mpr (ht.elim (fun h => (memSlotTimes h).1.trans_le (le_max_left _ _))
      (fun h => (memSlotTimes h).1.trans_le (le_max_right _ _)))
  have htrace : rs.flatten.Sublist (stageTrace g (script (W19ControlShape.root d)) cap) := by
    rw [stageRange]
    change (M.first :: M.second :: M.rest).flatten.Sublist _
    rw [M.trace]
    exact htime.flatMap ev
  have sorted := stageTraceIncreasing g hg (script (W19ControlShape.root d)) cap [] (by simp)
  rw [List.append_nil] at sorted
  obtain ⟨keep,hkeep⟩ := chooseRunCuts rs M.ends
    ((List.pairwise_cons.mp sorted).2.sublist (shrinksNumbers (shrinksOfSublist htrace)))
  obtain ⟨t,_,tm,tx⟩ := W19StageLeafPrune.slot g i x keep hi
  obtain ⟨u,_,um,uy⟩ := W19StageLeafPrune.slot g j y keep hj
  rw [branchTimes,he] at tm
  rw [branchTimes,hf] at um
  have left : LeafMask keep t (sideRuns rs) := by rw [show sideRuns rs = _ from M.left]; exact tm
  have right : LeafMask keep u (sideRuns rs.tail) := by rw [show sideRuns rs.tail = _ from M.right]; exact um
  obtain ⟨s,b,hw,hs⟩ := weaveRunChoice keep rs hkeep M.starts left right
  have hwhole := hs.ofRightSublist htrace
  obtain ⟨ordered,spaced⟩ := W19PhysicalStages.clock g hg _ cap hw hwhole
  exact ⟨t.map event,u.map event,s.map event,b,tx,uy,W19PhysicalStages.weave hw,ordered,spaced⟩
end W19StagePairs
