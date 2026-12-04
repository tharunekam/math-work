/- SPDX-License-Identifier: Apache-2.0
Three physical slots and the exact three cut counts. The parity of a pair's
count selects its current turn; actual increasing floors are carried by Holds.
-/
import W19ExactEmissions
namespace W19ExactBoard
open W19ClockTraps W19PredictedHeader W19GlobalTurns W19ExactChoices W19ExactFinish W19ExactEmissions

structure Board where
  a : Option Opened
  b : Option Opened
  c : Option Opened
  counts : Clocks

structure Event where
  owner : Owner
  reader : HeaderReader
  cmd : Command

def start : Board := ⟨none,none,none,⟨0,0,0⟩⟩
def leftNow (n : ℕ) : Bool := decide (n%2=0)

def Active (g : Family) (board : Board) : Prop :=
  Holds g (slot board.a) (slot board.b) (slot board.c)
    (leftNow board.counts.ab) (leftNow board.counts.ac) (leftNow board.counts.bc)

def put (board : Board) (o : Owner) (r : HeaderReader) (d : Opened) : Board :=
  let clocks := advance board.counts ⟨o,r.reads false,r.reads true⟩
  match o with
  | .a => ⟨some d,board.b,board.c,clocks⟩
  | .b => ⟨board.a,some d,board.c,clocks⟩
  | .c => ⟨board.a,board.b,some d,clocks⟩

def step (lp rp : List ℕ) (board : Board) (e : Event) : Option Board :=
  match e.owner with
  | .a =>
    if leftNow board.counts.ab=true ∧ leftNow board.counts.ac=true then
      (fire board.a e.cmd e.reader lp lp).map (put board .a e.reader)
    else none
  | .b =>
    if leftNow board.counts.ab=false ∧ leftNow board.counts.bc=true then
      (fire board.b e.cmd e.reader rp lp).map (put board .b e.reader)
    else none
  | .c =>
    if leftNow board.counts.ac=false ∧ leftNow board.counts.bc=false then
      (fire board.c e.cmd e.reader rp rp).map (put board .c e.reader)
    else none

private theorem afterLeft {n : ℕ} (r : Bool) (h : leftNow n=true) :
    leftNow (n+bit r)=!r := by
  have e : n%2=0 := of_decide_eq_true h
  cases r <;> simp [leftNow,bit,e]
  omega

private theorem afterRight {n : ℕ} (r : Bool) (h : leftNow n=false) :
    leftNow (n+bit r)=r := by
  have e : n%2≠0 := of_decide_eq_false h
  cases r <;> simp [leftNow,bit,e]
  omega

private theorem witness {A B : Type} {s : Option A} {f : A → B} {out : B}
    (h : s.map f=some out) : ∃ a,s=some a ∧ f a=out := by
  cases s with
  | none => contradiction
  | some a => exact ⟨a,rfl,Option.some.inj h⟩

theorem step_sound (g : Family) (board : Board) (e : Event) (result : Board)
    (ok : step g.leftRecord g.rightRecord board e=some result) (h : Active g board) :
    Active g result := by
  rcases e with ⟨o,r,cmd⟩
  cases o with
  | a =>
    simp only [step] at ok
    split at ok
    next turns =>
      obtain ⟨d,valid,rfl⟩ := witness ok
      have hh := emitA g cmd r d valid (by simpa only [Active,turns.1,turns.2] using h)
      simpa only [Active,put,advance,slot,afterLeft _ turns.1,afterLeft _ turns.2] using hh
    next => contradiction
  | b =>
    simp only [step] at ok
    split at ok
    next turns =>
      obtain ⟨d,valid,rfl⟩ := witness ok
      have hh := emitB g cmd r d valid (by simpa only [Active,turns.1,turns.2] using h)
      simpa only [Active,put,advance,slot,afterRight _ turns.1,afterLeft _ turns.2] using hh
    next => contradiction
  | c =>
    simp only [step] at ok
    split at ok
    next turns =>
      obtain ⟨d,valid,rfl⟩ := witness ok
      have hh := emitC g cmd r d valid (by simpa only [Active,turns.1,turns.2] using h)
      simpa only [Active,put,advance,slot,afterRight _ turns.1,afterRight _ turns.2] using hh
    next => contradiction

end W19ExactBoard
