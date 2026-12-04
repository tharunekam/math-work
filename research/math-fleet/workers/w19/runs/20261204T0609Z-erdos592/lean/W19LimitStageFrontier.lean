/- SPDX-License-Identifier: Apache-2.0
Parse the physical height selected by the Builder, then run the frontier
parser on the remaining events of that same mixed-height stage table.
-/
import W19LimitStagePairs
import W19StageFrontierUpdate
namespace W19LimitStageFrontier
open Erdos591Proof W19LimitStagePairs W19StageFrontierTrace W19MarkedCuts W19FrontierCursor
  W19FrontierWeight W19RememberedPlay W19ControlShape W19PhysicalStages W19PlainFinish
noncomputable section

def cursor : List OEvent → Option Frontier
  | .builder d::s => rootRun d (control s)
  | _ => none

theorem cursor_append {s : List OEvent} {F : Frontier} (live : cursor s=some F) (v : List OEvent) :
    cursor (s++v)=run (some F) (control v) := by
  cases s with
  | nil => cases live
  | cons e s =>
    cases e with
    | cut | architect => cases live
    | builder d =>
      change rootRun d (control (s++v))=_
      rw [control_append,root_append live]

abbrev tr := W19LimitStagePairs.trace
abbrev tb := W19LimitStagePairs.table
abbrev ce := W19LimitStagePairs.cell
abbrev mixed := W19LimitStagePairs.raw
def rankAt (g : ℕ → ℕ) (i : ℕ) := (tb g i).bound+1

theorem final_cursor {g : ℕ → ℕ} (hg : StrictMono g) (j : ℕ) {x} (done : (tb g j).slot j=.inl x) :
    cursor (tr g j)=some [] := by
  have rd := reads _ (HeightTwoGame.finalStageReads g mixed j x done).1
  obtain ⟨d,t,v,word,rfl,inside⟩ := rootRead rd
  have ord := HeightTwoGame.stageTraceIncreasing g hg mixed j [] (by simp)
  rw [List.append_nil] at ord
  have subs := (HeightTwoGame.branchTraceSublist g mixed j).filterMap HeightTwoGame.Event.number
  have sorted : (0::((tr g j).map event).filterMap Event.number).Pairwise (·<·) := by
    rw [numbers]; exact ord.sublist (subs.cons_cons 0)
  change (tr g j).map event=_ at word
  rw [word] at sorted
  have tailSorted : (0::t.filterMap Event.number).Pairwise (·<·) :=
    sorted.sublist ((List.sublist_cons_self _ _).cons_cons 0)
  have ok := actual_done inside tailSorted
  cases eq : tr g j with
  | nil => rw [eq] at word; cases word
  | cons act tail =>
    rw [eq,List.map_cons] at word
    obtain ⟨front,back⟩ := List.cons.inj word
    cases act with
    | cut | architect => cases front
    | builder h =>
      obtain rfl := Event.builder.inj front
      rw [←back] at ok
      exact ok

theorem extension {g : ℕ → ℕ} (hg : StrictMono g) (i : ℕ) :
    ∃ more,cursor (tr g i++more)=some [] := by
  cases e : (tb g i).slot i with
  | inl x => exact ⟨[],by rw [List.append_nil]; exact final_cursor hg i e⟩
  | inr p =>
    obtain ⟨j,v,desc,finished⟩ := HeightTwoGame.finalDescendant g mixed p i e
    obtain ⟨more,eq⟩ := HeightTwoGame.branchExtends g mixed desc
    exact ⟨more,eq ▸ final_cursor hg j finished⟩

theorem new_slot (g : ℕ → ℕ) (t : ℕ) : (tb g (t+1)).slot (t+1)=(ce g t).result :=
  HeightTwoGame.newSlot g mixed t

theorem cell_end (g : ℕ → ℕ) (t : ℕ) {p} (hp : (ce g t).result=.inr p) :
    ∃ u,(ce g t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  have he := HeightTwoGame.stageBatchEnd g mixed t
  rw [hp] at he
  exact he

theorem drive {g : ℕ → ℕ} (hg : StrictMono g) (t h k : ℕ) (F : Frontier) (prior segment : List OEvent)
    (pre : cursor prior=some (h::F)) (decomp : tr g (t+1)=prior++segment)
    (sig : control segment=List.replicate k (.architect (rankAt g t))++lastSig (ce g t).result) :
    k=h ∧ cursor (tr g (t+1))=some (batch h (rankAt g t)++F) ∧
      ∃ u,(ce g t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  cases fin : (ce g t).result with
  | inl x =>
    have done := final_cursor hg (t+1) ((new_slot g t).trans fin)
    rw [decomp,cursor_append pre,sig,fin] at done
    exact (repeated_no_done h F k _ (by simpa only [lastSig,List.append_nil] using done)).elim
  | inr p =>
    obtain ⟨more,ext⟩ := extension hg (t+1)
    rw [decomp,List.append_assoc,cursor_append pre,control_append,run_append] at ext
    cases valid : run (some (h::F)) (control segment) with
    | none => rw [valid,run_none] at ext; contradiction
    | some next =>
      rw [sig,fin] at valid
      obtain ⟨kh,front⟩ := repeated_cut h F k _ valid
      refine ⟨kh,?_,cell_end g t fin⟩
      rw [decomp,cursor_append pre,sig,fin,valid,front]

theorem child {g : ℕ → ℕ} (hg : StrictMono g) {i h : ℕ} {F : Frontier}
    (pre : cursor (tr g i)=some (h::F)) (k : ℕ) :
    let t := Nat.pair i k
    k≤rankAt g t ∧ cursor (tr g (t+1))=some (batch h (rankAt g t)++F) ∧
      control (ce g t).events=List.replicate h (.architect (rankAt g t))++[.cut] ∧
      ∃ u,(ce g t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  let t := Nat.pair i k
  have dep : tr g (t+1)=tr g i++(ce g t).events := by simp [tr,t,W19LimitStagePairs.trace,HeightTwoGame.branchTrace]
  have lo : k≤rankAt g t :=
    ((Nat.right_le_pair _ _).trans ((HeightTwoGame.stageBoundMono g mixed).id_le t)).trans (Nat.le_succ _)
  have pending : ∃ p,(tb g i).slot i=.inr p := by
    cases e : (tb g i).slot i with
    | inr p => exact ⟨p,rfl⟩
    | inl v => have he := final_cursor hg i e; rw [pre] at he; cases he
  obtain ⟨p,hp⟩ := pending
  have eq := HeightTwoGame.stageBatchAtPair g mixed i k p hp
  obtain ⟨m,signal⟩ := next_control g (rankAt g t) p (rankAt g t)
  change ce g t=HeightTwoGame.nextBatch g (rankAt g t) p (rankAt g t) at eq
  rw [←eq] at signal
  obtain ⟨rfl,nxt,cut⟩ := drive hg t h m F _ _ pre dep signal
  refine ⟨lo,nxt,?_,cut⟩
  cases res : (ce g t).result with
  | inr p => simpa only [res,lastSig] using signal
  | inl x =>
    have end' := HeightTwoGame.stageBatchEnd g mixed t
    rw [res] at end'
    obtain ⟨u,cu,_⟩ := cut
    exact (end' (cu ▸ List.mem_append_right _ (List.mem_singleton_self _))).elim

end
end W19LimitStageFrontier
