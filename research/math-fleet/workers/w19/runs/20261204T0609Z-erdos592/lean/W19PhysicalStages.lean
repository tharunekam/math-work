/- SPDX-License-Identifier: Apache-2.0
Use the actual universal stage table of @aliuyar1234's accepted Erdős 591
proof (upstream 618a8ba165fb9d0097808c5bf546444d1790f289) at physical height
three. Completed slots retain their physical values. A woven subhistory
of that same chronological table inherits its strict clock and spacing.
-/
import W19FullPhysicalFamily
namespace W19PhysicalStages
open Erdos591Proof W19MarkedCuts W19WeaveTokens W19PlainFinish W19ControlShape
  W19SparseBuilderLoss W19CursorTransfer
abbrev OScript := HeightTwoGame.Script
abbrev OEvent := HeightTwoGame.Event

def script {A : Type} : Script A→OScript A
  | .done a => .done a
  | .builder t => .builder fun n => script (t n)
  | .architect t => .architect fun n => script (t n)
  | .cut t => .cut (script t)

def event : OEvent→Event
  | .cut => .cut
  | .builder n => .builder n
  | .architect n => .architect n

theorem reads {A : Type} (p : Script A) {s a} (r : HeightTwoGame.Reads (script p) s a) :
    Reads p (s.map event) a := by
  induction p generalizing s with
  | done x => cases r; exact .done _
  | architect t ih => cases r with | architect rr => exact .architect (ih _ rr)
  | builder t ih => cases r with | builder rr => exact .builder (ih _ rr)
  | cut t ih => cases r with | cut rr => exact .cut (ih rr)

theorem weave {l r s : List OEvent} {b t : Bool} (w : HeightTwoGame.Weave b l r s t) :
    Weave b (l.map event) (r.map event) (s.map event) t := by
  have iscut (e : OEvent) : event e=Event.cut ↔ e=HeightTwoGame.Event.cut := by cases e <;> simp [event]
  have notin {xs : List OEvent} (h : HeightTwoGame.Event.cut∉xs) : Event.cut∉xs.map event := by
    intro bad
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp bad
    exact h ((iscut e).mp eq ▸ mem)
  induction w with
  | finishLeft h => exact .finishLeft (notin h)
  | finishRight h => exact .finishRight (notin h)
  | leftMove h _ ih => exact .leftMove (fun eq => h ((iscut _).mp eq)) ih
  | rightMove h _ ih => exact .rightMove (fun eq => h ((iscut _).mp eq)) ih
  | leftCut _ ih => exact .leftCut ih
  | rightCut _ ih => exact .rightCut ih

theorem spaced (g : ℕ→ℕ) (p : List ℕ) (s : List OEvent) :
    Spaced g p (s.map event) ↔ HeightTwoGame.Spaced g p s := by
  induction s generalizing p with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | cut => rfl
    | architect n => exact ih _
    | builder n => exact and_congr_right fun _ => ih _

theorem numbers (s : List OEvent) :
    (s.map event).filterMap Event.number=s.filterMap HeightTwoGame.Event.number := by
  induction s with
  | nil => rfl
  | cons e s ih => cases e <;> simp only [List.map_cons,List.filterMap_cons,event,Event.number,HeightTwoGame.Event.number,ih]

def staged (d : ℕ) (g : ℕ→ℕ) : Set (Value (d+1)) := {x |
    ∃ i,(HeightTwoGame.stageTable g (script (root d)) i).slot i=.inl x}

theorem completed {d : ℕ} {g : ℕ→ℕ} {x : Value (d+1)} (mem : x∈staged d g) :
    ∃ i,Reads (root d) ((HeightTwoGame.branchTrace g (script (root d)) i).map event) x := by
  obtain ⟨i,hi⟩ := mem
  exact ⟨i,reads _ (HeightTwoGame.finalStageReads g _ i x hi).1⟩

theorem clock {A : Type} (g : ℕ→ℕ) (hg : StrictMono g) (p : Script A) (i : ℕ)
    {l r s : List OEvent} {side} (w : HeightTwoGame.Weave true l r s side)
    (shrinks : HeightTwoGame.Shrinks s (HeightTwoGame.stageTrace g (script p) i)) :
    (0::(s.map event).filterMap Event.number).Pairwise (·<·) ∧ Spaced g [] (s.map event) := by
  obtain ⟨sorted,late⟩ := HeightTwoGame.spacedStageWeave g hg (script p) i w shrinks
  exact ⟨(numbers s).symm ▸ sorted,(spaced g [] s).mpr late⟩
end W19PhysicalStages
