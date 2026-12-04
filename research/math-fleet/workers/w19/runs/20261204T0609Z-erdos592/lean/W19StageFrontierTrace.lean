/- SPDX-License-Identifier: Apache-2.0
The actual stageTable and nextBatch are by @aliuyar1234, accepted Erdos 591
commit 618a8ba165fb9d0097808c5bf546444d1790f289. The two branch-signature
and physical-end proofs adapt its batchControl and batchEnd at arbitrary
endpoint type using the W19PhysicalStages translation.
-/
import W19FrontierCursor
import W19TwoPart6
namespace W19StageFrontierTrace
open Erdos591Proof W19MarkedCuts W19ControlShape W19CursorTransfer W19PhysicalStages W19FrontierCursor
noncomputable section
abbrev Sig := W19MarkedCuts.Event
def control (s : List OEvent) := (s.map event).filter keepControl
def lastSig {A : Type} : Sum A (OScript A) → List Sig
  | .inl _ => []
  | .inr _ => [.cut]

theorem control_append (a b : List OEvent) : control (a++b)=control a++control b := by
  simp [control]

theorem next_control {A : Type} (g : ℕ → ℕ) (r : ℕ) (p : OScript A) (n : ℕ) :
    ∃ k,control (HeightTwoGame.nextBatch g r p n).events =
      List.replicate k (.architect r)++lastSig (HeightTwoGame.nextBatch g r p n).result := by
  induction p generalizing n with
  | done | cut => exact ⟨0,rfl⟩
  | architect f ih =>
    obtain ⟨k,eq⟩ := ih r (HeightTwoGame.advance n r)
    exact ⟨k+1,congrArg (W19MarkedCuts.Event.architect r :: ·) eq⟩
  | builder f ih => exact ih (g (n+1)) (HeightTwoGame.advance n (g (n+1)))

theorem next_end {A : Type} (g : ℕ → ℕ) (r : ℕ) (p : OScript A) (n : ℕ) :
    match (HeightTwoGame.nextBatch g r p n).result with
    | .inl _ => HeightTwoGame.Event.cut∉(HeightTwoGame.nextBatch g r p n).events
    | .inr _ => ∃ u,(HeightTwoGame.nextBatch g r p n).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  induction p generalizing n with
  | done => exact List.not_mem_nil
  | cut => exact ⟨[],rfl,List.not_mem_nil⟩
  | architect f ih =>
    specialize ih r (HeightTwoGame.advance n r)
    dsimp only [HeightTwoGame.nextBatch]
    split at * <;> rename_i eq
    · simpa using ih
    · obtain ⟨u,hu,hc⟩ := ih
      exact ⟨.architect r::u,congrArg _ hu,by simpa using hc⟩
  | builder f ih =>
    specialize ih (g (n+1)) (HeightTwoGame.advance n (g (n+1)))
    dsimp only [HeightTwoGame.nextBatch]
    split at * <;> rename_i eq
    · simpa using ih
    · obtain ⟨u,hu,hc⟩ := ih
      exact ⟨.builder (g (n+1))::u,congrArg _ hu,by simpa using hc⟩

abbrev raw (d : ℕ) := script (root d)
abbrev table (g : ℕ → ℕ) (d i : ℕ) := HeightTwoGame.stageTable g (raw d) i
abbrev trace (g : ℕ → ℕ) (d i : ℕ) := HeightTwoGame.branchTrace g (raw d) i
abbrev cell (g : ℕ → ℕ) (d i : ℕ) := HeightTwoGame.stageBatch g (raw d) i
abbrev quota (g : ℕ → ℕ) (d i : ℕ) := (table g d i).bound+1
def parsed (g : ℕ → ℕ) (d i : ℕ) := rootRun d (control (trace g d i))

theorem new_slot (g : ℕ → ℕ) (d t : ℕ) : (table g d (t+1)).slot (t+1)=(cell g d t).result := by
  simp [table,cell,HeightTwoGame.stageTable,HeightTwoGame.stageBatch]

theorem cell_control (g : ℕ → ℕ) (d t : ℕ) :
    ∃ k,control (cell g d t).events=List.replicate k (.architect (quota g d t))++lastSig (cell g d t).result := by
  unfold cell HeightTwoGame.stageBatch HeightTwoGame.StageTable.batch
  split
  · exact ⟨0,rfl⟩
  · exact next_control .. 

theorem cell_end (g : ℕ → ℕ) (d t : ℕ) {p} (hp : (cell g d t).result=.inr p) :
    ∃ u,(cell g d t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  unfold cell HeightTwoGame.stageBatch HeightTwoGame.StageTable.batch at hp ⊢
  split at hp
  · cases hp
  · rename_i p0 eq
    have ok := next_end g (quota g d t) p0 (quota g d t)
    rw [hp] at ok
    exact ok

theorem final_parsed {g : ℕ → ℕ} (hg : StrictMono g) (d i : ℕ) {x}
    (hx : (table g d i).slot i=.inl x) : parsed g d i=some [] := by
  have hr := reads _ (HeightTwoGame.finalStageReads g (raw d) i x hx).1
  have all := HeightTwoGame.stageTraceIncreasing g hg (raw d) i [] (by simp)
  rw [List.append_nil] at all
  have sub := (HeightTwoGame.branchTraceSublist g (raw d) i).filterMap HeightTwoGame.Event.number
  apply actual_done hr
  rw [numbers]
  exact all.sublist (sub.cons_cons 0)

theorem complete_extension {g : ℕ → ℕ} (hg : StrictMono g) (d i : ℕ) :
    ∃ tail : List Sig, rootRun d (control (trace g d i)++tail)=some [] := by
  cases eq : (table g d i).slot i with
  | inl x => exact ⟨[],by rw [List.append_nil]; exact final_parsed hg d i eq⟩
  | inr p =>
    obtain ⟨j,x,desc,done⟩ := HeightTwoGame.finalDescendant g (raw d) p i eq
    obtain ⟨tail,ht⟩ := HeightTwoGame.branchExtends g (raw d) desc
    have ok := final_parsed hg d j done
    change rootRun d (control (HeightTwoGame.branchTrace g (raw d) j))=_ at ok
    rw [ht,control_append] at ok
    exact ⟨control tail,ok⟩

end
end W19StageFrontierTrace
