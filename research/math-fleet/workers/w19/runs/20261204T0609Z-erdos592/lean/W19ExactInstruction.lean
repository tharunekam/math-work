/- SPDX-License-Identifier: Apache-2.0
Executable, sound single-owner instruction for two arbitrary fixed full
Architect records. A root command opens its first retained subtree. A later
command asks the previous physical stack for the next retained sibling.
-/
import W19ExactRoute
namespace W19ExactInstruction
open W19ControlShape W19PlainFinish W19CursorTransfer W19PredictedHeader W19RecordedRoute
  W19LateCursorStack W19ExactChoices W19ExactRoute W19GlobalTurns
open W19PrefixLive (Plans Position)

abbrev Layers := List (HeaderReader × List HeaderReader)

def ladder (xs : Layers) : Route xs.length 0 :=
  match xs with
  | [] => .stay
  | (tag,siblings)::rest => .down tag siblings (ladder rest)

inductive Instruction : Slot → Type where
  | fresh (t : HeaderReader) (siblings : List HeaderReader) (p : Route 2 0) : Instruction initial
  | again (x : Opened) (xs : Layers) : Instruction x.slot

structure Output where
  tag : HeaderReader
  dest : Opened

def through {d} (p : Route d 0) (t : HeaderReader) (ps : Plans) (ls rs lp rp : List ℕ) : Option Output :=
  if allowed p false lp ls t=true ∧ allowed p true rp rs t=true then
    some ⟨lastTag p t,⟨frames p ps,history p false t ls,history p true t rs⟩⟩
  else none

def check {source} (cmd : Instruction source) (lp rp : List ℕ) : Option Output :=
  match cmd with
  | .fresh t siblings p =>
    let nl := headerCount false (t::siblings)
    let nr := headerCount true (t::siblings)
    if Matches lp [] nl=true ∧ Matches rp [] nr=true then
      through p t [siblings] [nl] [nr] lp rp
    else none
  | .again x xs =>
    match seek 0 x.plans with
    | some (d,t,ps) =>
      if d=xs.length then through (ladder xs) t ps x.l x.r lp rp else none
    | none => none

theorem through_sound {f lp rp d} (hf : StrictMono f) (L : Lens V f lp) (R : Lens V f rp)
    (p : Route d 0) (t : HeaderReader) (ps : Plans) (ls rs : List ℕ) (out : Output)
    (ok : through p t ps ls rs lp rp=some out) (floor : ℕ) (h : Ready L R d t ps ls rs floor) :
    Emitted L R out.tag out.dest floor := by
  unfold through at ok
  split at ok
  next guard =>
    obtain rfl := Option.some.inj ok
    exact issue hf (walk hf p guard.1 guard.2 h)
  next => contradiction

theorem sound {source f lp rp} (hf : StrictMono f) (L : Lens V f lp) (R : Lens V f rp)
    (cmd : Instruction source) (out : Output) (ok : check cmd lp rp=some out)
    (i : Carried source.layout) (a b floor : ℕ)
    (hl : L.win source.l (view i false) a) (hr : R.win source.r (view i true) b) :
    Emitted L R out.tag out.dest floor := by
  cases cmd with
  | fresh t sib p =>
    simp only [check] at ok
    split at ok
    next quotas =>
      exact through_sound hf L R p t _ _ _ out ok floor
        (roots hf L R t sib quotas.1 quotas.2 a b floor hl hr)
    next => contradiction
  | again x xs =>
    cases hs : seek 0 x.plans with
    | none => simp [check,hs] at ok
    | some found =>
      rcases found with ⟨d,t,ps⟩
      simp only [check,hs] at ok
      split at ok
      next depth =>
        subst d
        have es := (congrArg (seek 0) i.property).trans hs
        apply through_sound hf L R (ladder xs) t ps x.l x.r out ok floor
        exact next i.val.stack i.val.value xs.length t ps es f hf (L.win x.l) (R.win x.r)
          (L.build x.l) (R.build x.r) a b floor hl hr
      next => contradiction

theorem oneLeaf :
    check (.fresh .both [] (.down .both [] (.down .both [] .stay))) [1,0,0] [1,0,0] =
      some ⟨.both,⟨[[],[],[]],[1,0,0],[1,0,0]⟩⟩ := rfl

theorem wrongQuota :
    check (.fresh .both [] (.down .both [] (.down .both [] .stay))) [1,0,0] [2,0,0] = none := rfl

end W19ExactInstruction
