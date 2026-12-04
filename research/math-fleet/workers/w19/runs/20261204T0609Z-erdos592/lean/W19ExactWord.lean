/- SPDX-License-Identifier: Apache-2.0
Run a finite chronological word against two fixed full Architect records.
Every event must succeed. A final C handoff checks both incident turns and
all three owners' initializations, including every retained C frame.
-/
import W19ExactBoard
namespace W19ExactWord
open W19GlobalTurns W19ExactChoices W19ExactFinish W19ExactBoard W19ExactEmissions W19FamilyReduction

def run (lp rp : List ℕ) (board : Board) : List Event → Option Board
  | [] => some board
  | e::es => (step lp rp board e).bind fun b => run lp rp b es

def closing (board : Board) : Bool :=
  match board.a,board.b,board.c with
  | some _,some _,some z => decide (leftNow board.counts.ac=false ∧ leftNow board.counts.bc=false ∧
      z.plans.all List.isEmpty=true)
  | _,_,_ => false

def accepts (lp rp : List ℕ) (es : List Event) : Bool :=
  match run lp rp start es with
  | some b => closing b
  | none => false

def ExactTriangle (g : Family) : Prop :=
  ∃ a b c side,
    g.pay (some ((g.leftRecord,a),(g.rightRecord,b),side)) ∧
    g.pay (some ((g.leftRecord,a),(g.rightRecord,c),true)) ∧
    g.pay (some ((g.leftRecord,b),(g.rightRecord,c),true))

theorem run_sound (g : Family) (es : List Event) (board last : Board)
    (ok : run g.leftRecord g.rightRecord board es=some last) (h : Active g board) :
    Active g last := by
  induction es generalizing board with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact h
  | cons e es ih =>
    cases he : step g.leftRecord g.rightRecord board e with
    | none => simp [run,he] at ok
    | some b =>
      apply ih b _ (step_sound g board e b he h)
      simpa only [run,he,Option.bind_some] using ok

theorem closing_sound (g : Family) (board : Board) (complete : closing board=true)
    (active : Active g board) : ExactTriangle g := by
  rcases board with ⟨a,b,c,s⟩
  cases a <;> cases b <;> cases c <;> try contradiction
  case some.some.some x y z =>
    obtain ⟨ha,hb,he⟩ := of_decide_eq_true complete
    apply finishExact g x y z (leftNow s.ab)
    · simpa using he
    · simpa only [Active,slot,ha,hb] using active

theorem start_sound (g : Family) (floor : ℕ) (win : RootWin g.f g.pay floor) : Active g start :=
  ⟨(),(),(),⟨floor,floor,floor⟩,win,win,win⟩

theorem certificate (g : Family) (es : List Event) (ok : accepts g.leftRecord g.rightRecord es=true)
    (floor : ℕ) (win : RootWin g.f g.pay floor) : ExactTriangle g := by
  cases h : run g.leftRecord g.rightRecord start es with
  | none => simp [accepts,h] at ok
  | some last =>
    apply closing_sound g last
    · simpa only [accepts,h] using ok
    · exact run_sound g es start last h (start_sound g floor win)

end W19ExactWord
