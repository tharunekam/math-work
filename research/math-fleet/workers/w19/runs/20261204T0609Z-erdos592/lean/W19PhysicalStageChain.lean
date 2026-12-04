/- SPDX-License-Identifier: Apache-2.0
Every stage in a minimal completed physical root branch starts cleanly,
and every nonfinal stage ends at a marked leaf. This ports the accepted
Erdős 591 minimalCellChain induction of @aliuyar1234 (upstream
618a8ba165fb9d0097808c5bf546444d1790f289, lines 4453–4504) to any
positive physical height using the exact token transcript of that read.
-/
import W19PhysicalStages
import W19TwoPart8
namespace W19PhysicalStageChain
open Erdos591Proof HeightTwoGame W19PhysicalStages W19CursorTransfer W19PhysicalTrace
def oldEvent : W19MarkedCuts.Event→OEvent
  | .builder n => .builder n
  | .architect n => .architect n
  | .cut => .cut

theorem inverse (e : OEvent) : oldEvent (event e)=e := by cases e <;> rfl

private theorem annotated (ts : List Token) (b : Bool) :
    afterBuilder b ((ts.flatMap Token.trace).map oldEvent) := by
  induction ts generalizing b with
  | nil => trivial
  | cons t ts ih =>
    cases t with
    | arch n => exact ih false
    | index n | cell n => exact ih true
    | marked n => exact ⟨rfl,ih false⟩

theorem finishedProper (d : ℕ) (g : ℕ→ℕ) (hg : StrictMono g) (j : ℕ) (x : Value (d+1))
    (hj : (stageTable g (script (W19ControlShape.root d)) j).slot j=.inl x) :
    afterBuilder false (branchTrace g (script (W19ControlShape.root d)) j) := by
  let p := script (W19ControlShape.root d)
  let s := branchTrace g p j
  have sorted : (0::(stageTrace g p j).filterMap HeightTwoGame.Event.number).Pairwise (·<·) := by
    simpa only [List.append_nil] using stageTraceIncreasing g hg p j [] (by simp)
  have hs : (0::(s.map event).filterMap W19MarkedCuts.Event.number).Pairwise (·<·) := by
    rw [numbers]
    exact sorted.sublist (((branchTraceSublist g p j).filterMap _).cons_cons 0)
  have rd := W19PhysicalStages.reads _ (finalStageReads g p j x hj).1
  obtain ⟨ts,tr,_,_⟩ := rootPhysical d rd hs
  have h := annotated ts false
  rw [tr,List.map_map] at h
  simpa [Function.comp_def,inverse,p] using h

theorem chain (d : ℕ) (g : ℕ → ℕ) (hg : StrictMono g) (j : ℕ) (x : Value (d+1))
    (hj : (stageTable g (script (W19ControlShape.root d)) j).slot j = .inl x)
    (minj : ∀ k < j, (stageTable g (script (W19ControlShape.root d)) k).slot k ≠ .inl x) :
    CellChain (fun t => (stageBatch g (script (W19ControlShape.root d)) t).events) (slotTimes j) := by
  have pending {i : ℕ} (hi : i < j) (ha : Relation.ReflTransGen SlotChild i j) :
      ∃ p, (stageTable g (script (W19ControlShape.root d)) i).slot i = .inr p := by
    cases he : (stageTable g (script (W19ControlShape.root d)) i).slot i with
    | inr p => exact ⟨p,rfl⟩
    | inl y =>
      have hy := Sum.inl.inj ((inheritFinal g (script (W19ControlShape.root d)) ha he).symm.trans hj)
      subst y
      exact (minj i hi he).elim
  have proper (t : ℕ) (ht : t ∈ slotTimes j) :
      afterBuilder false (stageBatch g (script (W19ControlShape.root d)) t).events := by
    have hall := finishedProper d g hg j x hj
    obtain ⟨w,hw⟩ := finalPrefix g (script (W19ControlShape.root d)) (memSlotTimes ht).2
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
      have he := stageBatchEnd g (script (W19ControlShape.root d)) u
      rw [hp] at he
      obtain ⟨earlierMoves,he,_⟩ := he
      change afterBuilder false (branchTrace g (script (W19ControlShape.root d)) i ++ _) at hall
      rw [hu,branchTrace,he,List.append_assoc,List.append_assoc] at hall
      apply afterCutTail (branchTrace g (script (W19ControlShape.root d)) (Nat.unpair u).1 ++ earlierMoves) _ false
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
    have he := stageBatchEnd g (script (W19ControlShape.root d)) t
    rw [hp] at he
    obtain ⟨u,hu,_⟩ := he
    have h := proper t ht
    rw [hu] at h ⊢
    exact endAfterBuilder u h

end W19PhysicalStageChain
