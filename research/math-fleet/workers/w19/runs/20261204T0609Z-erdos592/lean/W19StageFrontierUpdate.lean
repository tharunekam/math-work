/- SPDX-License-Identifier: Apache-2.0
Every concrete child of a parsed nonempty stage has the exact residual
budget and ends at one physical cut. Initial stages read the raw root quota.
The table and its paired scheduling are imported from @aliuyar1234's
accepted 591 proof, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19StageFrontierTrace
namespace W19StageFrontierUpdate
open Erdos591Proof W19FrontierWeight W19RootFrontierWeight W19PhysicalStages W19FrontierCursor
  W19StageFrontierTrace W19MarkedCuts W19ControlShape W19CursorTransfer
noncomputable section

theorem drive {g : ℕ → ℕ} (hg : StrictMono g) (d t h k : ℕ) (F : Frontier) (base : List Sig)
    (beg : rootRun d base=some (h::F))
    (eq : control (trace g d (t+1))=base++(List.replicate k (.architect (quota g d t))++
      lastSig (cell g d t).result)) :
    k=h ∧ parsed g d (t+1)=some (batch h (quota g d t)++F) ∧
    ∃ u,(cell g d t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  let r := quota g d t
  cases he : (cell g d t).result with
  | inl x =>
    have done := final_parsed hg d (t+1) ((new_slot g d t).trans he)
    change rootRun d (control (trace g d (t+1)))=_ at done
    rw [eq,he,root_append beg] at done
    exact (repeated_no_done h F k r (by simpa only [lastSig,List.append_nil] using done)).elim
  | inr p =>
    have cut := cell_end g d t he
    obtain ⟨back,finished⟩ := complete_extension hg d (t+1)
    let segment : List Sig := List.replicate k (.architect r)++[.cut]
    have split : control (trace g d (t+1))=base++segment := by
      rw [eq,he]; rfl
    rw [split,List.append_assoc,root_append beg,run_append] at finished
    cases valid : run (some (h::F)) segment with
    | none => rw [valid,run_none] at finished; contradiction
    | some next =>
      obtain ⟨kh,frontier⟩ := repeated_cut h F k r valid
      refine ⟨kh,?_,cut⟩
      change rootRun d (control (trace g d (t+1)))=_
      rw [split,root_append beg,valid,frontier]

theorem child {g : ℕ → ℕ} (hg : StrictMono g) {d i h : ℕ} {F : Frontier}
    (budget : parsed g d i=some (h::F)) (t : ℕ) (parent : (Nat.unpair t).1=i) :
    parsed g d (t+1)=some (batch h (quota g d t)++F) ∧
    control (cell g d t).events=List.replicate h (.architect (quota g d t))++[.cut] ∧
    ∃ u,(cell g d t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  have cat : trace g d (t+1)=trace g d i++(cell g d t).events := by
    rw [trace,HeightTwoGame.branchTrace,parent]
  obtain ⟨k,signal⟩ := cell_control g d t
  have eq := (congrArg control cat).trans ((control_append _ _).trans
    (congrArg (control (trace g d i) ++ ·) signal))
  obtain ⟨rfl,b,cut⟩ := drive hg d t h k F _ budget eq
  refine ⟨b,?_,cut⟩
  cases he : (cell g d t).result with
  | inl x =>
    obtain ⟨u,eu,_⟩ := cut
    have done : parsed g d (t+1)=some [] := final_parsed hg d (t+1) ((new_slot g d t).trans he)
    have absent : HeightTwoGame.Event.cut∉(cell g d t).events := by
      unfold cell HeightTwoGame.stageBatch HeightTwoGame.StageTable.batch at he ⊢
      split at he
      · exact List.not_mem_nil
      · rename_i p hp
        have hEnd := next_end g (quota g d t) p (quota g d t)
        rw [he] at hEnd
        exact hEnd
    exact (absent (eu ▸ List.mem_append_right _ (List.mem_singleton_self _))).elim
  | inr p => simpa only [he,lastSig] using signal

theorem child_at_pair {g : ℕ → ℕ} (hg : StrictMono g) {d i h : ℕ} {F : Frontier}
    (budget : parsed g d i=some (h::F)) (k : ℕ) :
    let t := Nat.pair i k
    k≤quota g d t ∧ parsed g d (t+1)=some (batch h (quota g d t)++F) ∧
      control (cell g d t).events=List.replicate h (.architect (quota g d t))++[.cut] ∧
      ∃ u,(cell g d t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  let t := Nat.pair i k
  have le : k≤t := by simpa [t] using Nat.unpair_right_le t
  exact ⟨(le.trans ((HeightTwoGame.stageBoundMono g (raw d)).id_le t)).trans (Nat.le_succ _),
    child hg budget t (by simp [t])⟩

/-- A real first batch at any paired zero-slot child chooses a positive raw
root quota, then exactly d interior Architect moves of the same rank. -/
theorem initial_child {g : ℕ → ℕ} (hg : StrictMono g) (d k : ℕ) :
    let t := Nat.pair 0 k
    let b := (table g d t).bound
    k≤b ∧ parsed g d (t+1)=some (batch d (b+1)++List.replicate b d) ∧
    ∃ u,(cell g d t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  let t := Nat.pair 0 k
  let b := (table g d t).bound
  let r := b+1
  have hp : (Nat.unpair t).1=0 := by simp [t]
  have stage := HeightTwoGame.stageBatchAtPair g (raw d) 0 k (raw d) rfl
  have start : cell g d t=HeightTwoGame.nextBatch g r (raw d) r := stage
  have traceeq : trace g d (t+1)=(cell g d t).events := by
    rw [trace,HeightTwoGame.branchTrace,hp,HeightTwoGame.branchTrace,List.nil_append]
  obtain ⟨m,hm⟩ := next_control g r (script (W19PlainFinish.Script.node r (sub d))) (HeightTwoGame.advance r r)
  have sig : control (trace g d (t+1))=[.architect r]++
      (List.replicate m (.architect r)++ lastSig (cell g d t).result) := by
    rw [traceeq,start]
    exact congrArg (W19MarkedCuts.Event.architect r :: ·) hm
  have begin : rootRun d [.architect r]=some (d::List.replicate b d) := rfl
  obtain ⟨_,out,cut⟩ := drive hg d t d m (List.replicate b d) _ begin sig
  have le : k≤t := by simpa [t] using Nat.unpair_right_le t
  exact ⟨le.trans ((HeightTwoGame.stageBoundMono g (raw d)).id_le t),out,cut⟩

end
end W19StageFrontierUpdate
