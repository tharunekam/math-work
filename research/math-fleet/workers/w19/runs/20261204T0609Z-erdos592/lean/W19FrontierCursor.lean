/- SPDX-License-Identifier: Apache-2.0
A physical control-trace parser for chronological pending heights. A cut
removes exactly the first pending leaf. Each interior digit r expands a
positive height into r+1 children.
-/
import W19RootFrontierWeight
import W19PhysicalStages
namespace W19FrontierCursor
open W19FrontierWeight W19RootFrontierWeight W19MarkedCuts W19CursorTransfer W19ControlShape
noncomputable section

def move : Option Frontier → Event → Option Frontier
  | some (0::F),.cut => some F
  | some ((h+1)::F),.architect r => some (List.replicate (r+1) h++F)
  | _,_ => none

def run (state : Option Frontier) : List Event → Option Frontier
  | [] => state
  | a::as => run (move state a) as

theorem run_append (st : Option Frontier) (a b : List Event) :
    run st (a++b)=run (run st a) b := by
  induction a generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem run_none (s : List Event) : run none s=none := by
  induction s with
  | nil => rfl
  | cons x xs ih => exact ih

def rootRun (d : ℕ) : List Event → Option Frontier
  | .architect r::s => run (some (List.replicate r d)) s
  | _ => none

theorem root_append {d : ℕ} {s : List Event} {F : Frontier}
    (parsed : rootRun d s=some F) (v : List Event) :
    rootRun d (s++v)=run (some F) v := by
  cases s with
  | nil => cases parsed
  | cons x s =>
    cases x with
    | builder | cut => cases parsed
    | architect r => exact (run_append _ _ _).trans (congrArg (fun st => run st v) parsed)

theorem repeated_no_done (h : ℕ) (F : Frontier) (k r : ℕ) :
    run (some (h::F)) (List.replicate k (.architect r))≠some [] := by
  induction k generalizing h F with
  | zero => intro e; cases e
  | succ k ih =>
    cases h with
    | zero =>
      change run none (List.replicate k (.architect r))≠some []
      rw [run_none]
      decide
    | succ h => exact ih h (List.replicate r h++F)

theorem repeated_cut (h : ℕ) (F : Frontier) (k r : ℕ) {next : Frontier}
    (valid : run (some (h::F)) (List.replicate k (.architect r)++[.cut])=some next) :
    k=h ∧ next=batch h r++F := by
  induction h generalizing F k with
  | zero =>
    cases k with
    | zero => exact ⟨rfl,(Option.some.inj valid).symm⟩
    | succ k =>
      change run none (List.replicate k (.architect r)++[.cut])=_ at valid
      rw [run_none] at valid
      contradiction
  | succ h ih =>
    cases k with
    | zero => cases valid
    | succ k =>
      obtain ⟨rfl,eq⟩ := ih (List.replicate r h++F) k valid
      exact ⟨rfl,by simpa only [batch,List.append_assoc] using eq⟩

theorem forest_run {d : ℕ} (xs : List (Shape d)) (pos : ∀ x∈xs,NonemptyNodes d x)
    (each : ∀ x,NonemptyNodes d x → ∀ F,run (some (d::F)) (code d x)=some F)
    (F : Frontier) : run (some (List.replicate xs.length d++F)) (xs.flatMap (code d))=some F := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,List.flatMap_cons,run_append]
    rw [each _ (pos x List.mem_cons_self)]
    exact ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))

theorem shape_run (d : ℕ) (x : Shape d) (pos : NonemptyNodes d x) (F : Frontier) :
    run (some (d::F)) (code d x)=some F := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    let xs : List (Shape d) := x
    have hp : 0<xs.length := List.length_pos_iff.mpr pos.1
    change run (some (List.replicate (xs.length-1+1) d++F)) (xs.flatMap (code d))=some F
    rw [show xs.length-1+1=xs.length by omega]
    exact forest_run xs pos.2 ih F

theorem actual_done {d : ℕ} {s : List Event} {x : Value (d+1)} (hr : Reads (root d) s x)
    (sorted : (0::s.filterMap Event.number).Pairwise (·<·)) :
    rootRun d (s.filter keepControl)=some [] := by
  obtain ⟨xs,pos,eq⟩ := actualRootControl d hr sorted
  rw [eq]
  simpa only [rootRun,List.append_nil] using forest_run xs pos (shape_run d) []

end
end W19FrontierCursor
