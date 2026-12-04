/- SPDX-License-Identifier: Apache-2.0
In the minimal terminal occurrence of an arbitrary-height physical root,
its full initial header is visible in its first batch. The interval argument
for ordering batches is adapted from @aliuyar1234's accepted Erdős 591 proof
at commit 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19ActualRootHeader
import W19PhysicalStageChain
namespace W19FirstStageOrder
open Erdos591Proof HeightTwoGame W19PhysicalStages W19CursorTransfer
private theorem branch {A : Type} (g : ℕ → ℕ) (p : HeightTwoGame.Script A) (i : ℕ) :
    branchTrace g p i = (slotTimes i).flatMap (fun t => (stageBatch g p t).events) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [branchTrace,slotTimes]
    | succ t =>
      rw [slotTimes,branchTrace,ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le t))]
      simp

theorem firstHeader (d : ℕ) (g : ℕ → ℕ) (hg : StrictMono g) (j : ℕ) (x : Value (d+1))
    (done : (stageTable g (script (W19ControlShape.root d)) j).slot j = .inl x)
    (minimal : ∀ i < j, (stageTable g (script (W19ControlShape.root d)) i).slot i ≠ .inl x) :
    ∃ (ms : List ℕ) (t : List OEvent),
      (stageBatch g (script (W19ControlShape.root d)) (firstStage j)).events =
        .architect ms.length :: ms.map Event.builder ++ .builder x.len :: t := by
  let p := script (W19ControlShape.root d)
  let ev := fun i => (stageBatch g p i).events
  obtain ⟨_,rs,hst⟩ := firstStageSpec (i:=j) (by rintro rfl; cases done)
  have eqn : branchTrace g p j = ev (firstStage j) ++ rs.flatMap ev := by
    rw [branch,hst]; rfl
  obtain ⟨q,ms,tail,rfl,shape⟩ := W19ActualRootHeader.slot d g j x done
  let head : List OEvent := .architect ms.length :: ms.map Event.builder ++ [.builder x.len]
  have starts : head <+: branchTrace g p j := ⟨tail,by simpa [head] using shape.symm⟩
  have chunk : ev (firstStage j) <+: branchTrace g p j := ⟨_,eqn.symm⟩
  have inside : head <+: ev (firstStage j) := by
    cases rs with
    | nil => simpa [eqn] using starts
    | cons u us =>
      have chain := W19PhysicalStageChain.chain d g hg j x done minimal
      rw [hst] at chain
      have lt := (List.pairwise_cons.mp chain.sorted).1 u List.mem_cons_self
      obtain ⟨a,v,endEq⟩ := chain.ends _ List.mem_cons_self u (by simp) lt
      have cut : Event.cut ∈ ev (firstStage j) := by change _ ∈ (stageBatch g p _).events; rw [endEq]; simp
      rcases List.prefix_or_prefix_of_prefix starts chunk with e|e
      · exact e
      · exact (show Event.cut ∉ head by simp [head]) (e.sublist.subset cut) |>.elim
  obtain ⟨t,ht⟩ := inside
  exact ⟨ms,t,by simpa [head] using ht.symm⟩

theorem firstArity (d : ℕ) (g : ℕ → ℕ) (hg : StrictMono g) (j : ℕ) (x : Value (d+1))
    (done : (stageTable g (script (W19ControlShape.root d)) j).slot j = .inl x)
    (minimal : ∀ i < j, (stageTable g (script (W19ControlShape.root d)) i).slot i ≠ .inl x) :
    let ev := (stageBatch g (script (W19ControlShape.root d)) (firstStage j)).events
    (readWordLabels true 0 ev).head? = some x.len ∧ x.len ∈ ev.filterMap Event.number := by
  obtain ⟨ms,t,h⟩ := firstHeader d g hg j x done minimal
  dsimp only
  rw [h]
  constructor
  · simp only [List.cons_append,readWordLabels,if_true,readIndexLabels,List.head?_cons]
  · exact List.mem_filterMap.mpr ⟨.builder x.len,by simp,rfl⟩

theorem orderedRoots (d : ℕ) (g : ℕ → ℕ) (hg : StrictMono g) {i j : ℕ} {x y : Value (d+1)}
    (hx : (stageTable g (script (W19ControlShape.root d)) i).slot i = .inl x)
    (hy : (stageTable g (script (W19ControlShape.root d)) j).slot j = .inl y)
    (minx : ∀ k < i, (stageTable g (script (W19ControlShape.root d)) k).slot k ≠ .inl x)
    (miny : ∀ k < j, (stageTable g (script (W19ControlShape.root d)) k).slot k ≠ .inl y)
    (hxy : x.len < y.len) : firstStage i < firstStage j := by
  obtain ⟨ha,hm⟩ := firstArity d g hg i x hx minx
  obtain ⟨hb,hn⟩ := firstArity d g hg j y hy miny
  rcases lt_trichotomy (firstStage i) (firstStage j) with h | h | h
  · exact h
  · rw [h] at ha
    exact (hxy.ne (Option.some.inj (ha.symm.trans hb))).elim
  · have hs := (stageInterval g hg _ hn).2
    have ht := (stageInterval g hg _ hm).1
    exact (hxy.asymm ((hs.trans ((stageBoundMono g _).monotone h)).trans_lt ht)).elim
end W19FirstStageOrder
