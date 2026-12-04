/- SPDX-License-Identifier: Apache-2.0
Each event names its expected physical reader mask. Check the mask, the
local source, and the two role-specific records before changing any pair turn.
-/
import W19ExactInstruction
import W19ExactFinish

namespace W19ExactEmissions
open W19PlainFinish W19PredictedHeader W19RecordedChoice W19RecordedRoute W19GlobalTurns
  W19ExactChoices W19ExactRoute W19ExactInstruction W19ExactFinish W19ClockTraps
open W19PrefixLive (signal)

inductive Command where
  | fresh (head : HeaderReader) (siblings : List HeaderReader) (path : Route 2 0)
  | again (layers : Layers)

def slot : Option Opened → Slot
  | none => initial
  | some pos => pos.slot

def typed (state : Option Opened) (cmd : Command) : Option (Instruction (slot state)) :=
  match state,cmd with
  | none,.fresh t sib p => some (.fresh t sib p)
  | some s,.again xs => some (.again s xs)
  | _,_ => none

def fire (state : Option Opened) (cmd : Command) (wanted : HeaderReader)
    (lp rp : List ℕ) : Option Opened := do
  let input ← typed state cmd
  let out ← check input lp rp
  if out.tag.reads false=wanted.reads false ∧ out.tag.reads true=wanted.reads true then
    some out.dest
  else none

theorem fire_sound {f lp rp} (hf : StrictMono f) (L : Lens V f lp) (R : Lens V f rp)
    (st : Option Opened) (cmd : Command) (r : HeaderReader) (dest : Opened)
    (ok : fire st cmd r lp rp=some dest) (i : Carried (slot st).layout) (a b floor : ℕ)
    (hl : L.win (slot st).l (view i false) a) (hr : R.win (slot st).r (view i true) b) :
    Emitted L R r dest floor := by
  cases hi : typed st cmd with
  | none => simp [fire,hi] at ok
  | some input =>
    cases ho : check input lp rp with
    | none => simp [fire,hi,ho] at ok
    | some out =>
      unfold fire at ok
      rw [hi] at ok
      change ((check input lp rp).bind fun z => if z.tag.reads false=r.reads false ∧
        z.tag.reads true=r.reads true then some z.dest else none)=some dest at ok
      rw [ho] at ok
      change (if out.tag.reads false=r.reads false ∧ out.tag.reads true=r.reads true then some out.dest else none)=some dest at ok
      split at ok
      next masks =>
        obtain rfl := Option.some.inj ok
        obtain ⟨p,hp,hz,h₁,h₂⟩ := sound hf L R input out ho i a b floor hl hr
        exact ⟨p,hp,hz,masks.1 ▸ h₁,masks.2 ▸ h₂⟩
      next => contradiction

private theorem flipL {f P} (p q : Script V) (a b : List ℕ) (r : Bool) (n : ℕ) :
    PairTurn f P true (markCounts (signal r p) a) (markCounts q b) n ↔
    PairTurn f P (!r) (markCounts p a) (markCounts q b) n := by cases r <;> rfl

private theorem flipR {f P} (p q : Script V) (a b : List ℕ) (r : Bool) (n : ℕ) :
    PairTurn f P false (markCounts p a) (markCounts (signal r q) b) n ↔
    PairTurn f P r (markCounts p a) (markCounts q b) n := by cases r <;> rfl

theorem emitA (g : Family) {x : Option Opened} {y z bc} (cmd : Command) (r : HeaderReader)
    (d : Opened) (ok : fire x cmd r g.leftRecord g.leftRecord=some d)
    (h : Holds g (slot x) y z true true bc) :
    Holds g d.slot y z (!(r.reads false)) (!(r.reads true)) bc := by
  obtain ⟨i,j,o,s,hp,hq,hr⟩ := h
  obtain ⟨p,pk,_,lp,lq⟩ := fire_sound g.mono
    (left g (view j false) y.l) (left g (view o false) z.l) x cmd r d ok
    i s.ab s.ac (max s.ab (max s.ac s.bc)) hp hq
  exact ⟨⟨p,pk⟩,j,o,⟨p.value,p.value,s.bc⟩,(flipL ..).mp lp,(flipL ..).mp lq,hr⟩

theorem emitB (g : Family) {y : Option Opened} {x z ac} (cmd : Command) (r : HeaderReader)
    (d : Opened) (ok : fire y cmd r g.rightRecord g.leftRecord=some d)
    (h : Holds g x (slot y) z false ac true) :
    Holds g x d.slot z (r.reads false) ac (!(r.reads true)) := by
  obtain ⟨i,j,o,s,hp,hq,hr⟩ := h
  obtain ⟨p,pk,_,lp,lr⟩ := fire_sound g.mono
    (right g (view i false) x.l) (left g (view o true) z.r) y cmd r d ok
    j s.ab s.bc (max s.ab (max s.ac s.bc)) hp hr
  exact ⟨i,⟨p,pk⟩,o,⟨p.value,s.ac,p.value⟩,(flipR ..).mp lp,hq,(flipL ..).mp lr⟩

theorem emitC (g : Family) {z : Option Opened} {x y ab} (cmd : Command) (r : HeaderReader)
    (d : Opened) (ok : fire z cmd r g.rightRecord g.rightRecord=some d)
    (h : Holds g x y (slot z) ab false false) :
    Holds g x y d.slot ab (r.reads false) (r.reads true) := by
  obtain ⟨i,j,o,s,hp,hq,hr⟩ := h
  obtain ⟨p,pk,_,lq,lr⟩ := fire_sound g.mono
    (right g (view i true) x.r) (right g (view j true) y.r) z cmd r d ok
    o s.ac s.bc (max s.ab (max s.ac s.bc)) hq hr
  exact ⟨i,j,⟨p,pk⟩,⟨s.ab,p.value,p.value⟩,hp,(flipR ..).mp lq,(flipR ..).mp lr⟩

end W19ExactEmissions
