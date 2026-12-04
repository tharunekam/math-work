/- SPDX-License-Identifier: Apache-2.0
Chronological stage merging depends only on exact pruning of each completed
read. This form applies to a Builder that chooses the physical height before
starting a fixed-height root. The generic merge and run-end selection come from
@aliuyar1234's accepted 591 proof, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19StagePairs
namespace W19PrunableStages
open Erdos591Proof HeightTwoGame W19PhysicalStages
noncomputable section

def Prunable {A : Type} (p : W19PlainFinish.Script A) : Prop :=
  ∀ {s x},W19MarkedCuts.Reads p s x → ∀ keep : ℕ → Bool,
    ∃ t,W19MarkedCuts.Reads p t x ∧ W19PhysicalLeafMask.LeafMask keep t s

theorem slot {A : Type} {base : W19PlainFinish.Script A} (pr : Prunable base)
    (g : ℕ → ℕ) (i : ℕ) (x : A) (keep : ℕ → Bool)
    (done : (stageTable g (script base) i).slot i=.inl x) :
    ∃ t,LeafMask keep t (branchTrace g (script base) i) ∧ W19MarkedCuts.Reads base (t.map event) x := by
  let s := branchTrace g (script base) i
  have rd := reads _ (finalStageReads g (script base) i x done).1
  obtain ⟨u,read,mask⟩ := pr rd keep
  obtain ⟨id1,id2⟩ := W19StageLeafPrune.inverseEvents u s
  refine ⟨u.map W19StageLeafPrune.legacy,?_,id1.symm ▸ read⟩
  change LeafMask keep _ s
  rw [← id2]
  exact W19StageLeafPrune.nativeMask mask

theorem chain {A : Type} {base : W19PlainFinish.Script A} (pr : Prunable base) (g : ℕ → ℕ)
    (j : ℕ) (x : A) (hj : (stageTable g (script base) j).slot j=.inl x)
    (minj : ∀ k < j,(stageTable g (script base) k).slot k≠.inl x) :
    CellChain (fun t => (stageBatch g (script base) t).events) (slotTimes j) := by
  have pending {i : ℕ} (hi : i < j) (ha : Relation.ReflTransGen SlotChild i j) :
      ∃ p, (stageTable g (script base) i).slot i = .inr p := by
    cases he : (stageTable g (script base) i).slot i with
    | inr p => exact ⟨p,rfl⟩
    | inl y =>
      have hy := Sum.inl.inj ((inheritFinal g (script base) ha he).symm.trans hj)
      subst y
      exact (minj i hi he).elim
  have proper (t : ℕ) (ht : t ∈ slotTimes j) :
      afterBuilder false (stageBatch g (script base) t).events := by
    obtain ⟨_,mask,_⟩ := slot pr g j x (fun _ => true) hj
    have hall := maskAfterBuilder mask false
    obtain ⟨w,hw⟩ := finalPrefix g (script base) (memSlotTimes ht).2
    rw [hw,branchTrace,List.append_assoc] at hall
    apply afterBuilderPrefix _ w false
    let i := (Nat.unpair t).1
    by_cases hi : i = 0
    · simpa only [show (Nat.unpair t).1 = 0 from hi,branchTrace,List.nil_append] using hall
    · obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hle : i ≤ t := Nat.unpair_left_le t
      have ha : SlotChild i (t+1) := ⟨t,rfl,rfl⟩
      obtain ⟨p,hp⟩ := pending (hle.trans_lt (memSlotTimes ht).1) ((memSlotTimes ht).2.head ha)
      rw [hu,newSlot] at hp
      have he := stageBatchEnd g (script base) u
      rw [hp] at he
      obtain ⟨earlierMoves,he,_⟩ := he
      change afterBuilder false (branchTrace g (script base) i ++ _) at hall
      rw [hu,branchTrace,he,List.append_assoc,List.append_assoc] at hall
      apply afterCutTail (branchTrace g (script base) (Nat.unpair u).1 ++ earlierMoves) _ false
      simpa only [List.append_assoc,List.singleton_append] using hall
  refine ⟨timesSorted _,?_,?_⟩
  · intro t ht u he
    have hp := proper t ht
    rw [he] at hp
    exact Bool.noConfusion hp.1
  · intro t ht v hv htv
    have hlt : t+1 < j := (Nat.succ_le_of_lt htv).trans_lt (memSlotTimes hv).1
    obtain ⟨p,hp⟩ := pending hlt (memSlotTimes ht).2
    rw [newSlot] at hp
    have he := stageBatchEnd g (script base) t
    rw [hp] at he
    obtain ⟨u,hu,_⟩ := he
    have h := proper t ht
    rw [hu] at h ⊢
    exact endAfterBuilder u h


theorem pair {A : Type} {base : W19PlainFinish.Script A} (pr : Prunable base)
    (g : ℕ → ℕ) (hg : StrictMono g) {i j : ℕ} {x y : A}
    (hi : (stageTable g (script base) i).slot i=.inl x)
    (hj : (stageTable g (script base) j).slot j=.inl y)
    (mini : ∀ k < i,(stageTable g (script base) k).slot k≠.inl x)
    (minj : ∀ k < j,(stageTable g (script base) k).slot k≠.inl y)
    (hab : firstStage i<firstStage j) :
    ∃ l r s side,W19MarkedCuts.Reads base l x ∧ W19MarkedCuts.Reads base r y ∧
      W19WeaveTokens.Weave true l r s side ∧ (0::s.filterMap W19MarkedCuts.Event.number).Pairwise (·<·) ∧
      W19SparseBuilderLoss.Spaced g [] s := by
  have hl := chain pr g i x hi mini
  have hr := chain pr g j y hj minj
  have dis (n : ℕ) (hn : n ∈ slotTimes i) (hm : n ∈ slotTimes j) :=
    hab.ne ((sameFirstStage hn).symm.trans (sameFirstStage hm))
  obtain ⟨_,l,he⟩ := firstStageSpec (i := i) (by rintro e; rw [e] at hi; cases hi)
  obtain ⟨_,r,hf⟩ := firstStageSpec (i := j) (by rintro e; rw [e] at hj; cases hj)
  rw [he] at hl dis
  rw [hf] at hr dis
  let ev (t : ℕ) := (stageBatch g (script base) t).events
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
  have htrace : rs.flatten.Sublist (stageTrace g (script base) cap) := by
    rw [W19StagePairs.stageRange]
    change (M.first :: M.second :: M.rest).flatten.Sublist _
    rw [M.trace]
    exact htime.flatMap ev
  have sorted := stageTraceIncreasing g hg (script base) cap [] (by simp)
  rw [List.append_nil] at sorted
  obtain ⟨keep,hkeep⟩ := chooseRunCuts rs M.ends
    ((List.pairwise_cons.mp sorted).2.sublist (shrinksNumbers (shrinksOfSublist htrace)))
  obtain ⟨t,tm,tx⟩ := slot pr g i x keep hi
  obtain ⟨u,um,uy⟩ := slot pr g j y keep hj
  rw [W19StagePairs.branchTimes,he] at tm
  rw [W19StagePairs.branchTimes,hf] at um
  have left : LeafMask keep t (sideRuns rs) := by rw [show sideRuns rs = _ from M.left]; exact tm
  have right : LeafMask keep u (sideRuns rs.tail) := by rw [show sideRuns rs.tail = _ from M.right]; exact um
  obtain ⟨s,b,hw,hs⟩ := weaveRunChoice keep rs hkeep M.starts left right
  have hwhole := hs.ofRightSublist htrace
  obtain ⟨ordered,spaced⟩ := W19PhysicalStages.clock g hg _ cap hw hwhole
  exact ⟨t.map event,u.map event,s.map event,b,tx,uy,W19PhysicalStages.weave hw,ordered,spaced⟩
end
end W19PrunableStages
