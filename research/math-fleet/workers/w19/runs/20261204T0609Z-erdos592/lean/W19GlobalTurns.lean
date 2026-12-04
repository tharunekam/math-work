/- SPDX-License-Identifier: Apache-2.0
Compose physical owner emissions while the third pair keeps its original
scripts, recorded histories and numeric clock. The emitted branch index
can carry newly learned quotas to subsequent causal moves.
-/
import W19FixedOpenings
namespace W19GlobalTurns
open W19RecordedChoice W19ControlShape W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19LateCursorStack W19LocalChoice W19PrefixLive W19LateBranchRules W19ShapeCodec W19ClockTraps

abbrev V := Value 3

structure Slot where
  layout : Option Plans
  l : List ℕ
  r : List ℕ

structure Opened where
  plans : Plans
  l : List ℕ
  r : List ℕ

def initial : Slot := ⟨none,[],[]⟩
def Opened.slot (d : Opened) : Slot := ⟨some d.plans,d.l,d.r⟩

def Carried : Option Plans → Type
  | none => Unit
  | some ps => {p : Position 3 // pending p.stack=ps}

def view {layout : Option Plans} (x : Carried layout) (b : Bool) : Script V :=
  match layout,x with
  | none,_ => root 2
  | some _,p => p.val.script b

structure Game where
  f : ℕ → ℕ
  mono : StrictMono f
  P : Pay V V
  Q : Pay V V
  R : Pay V V
  famP : Promised P 0
  famQ : Promised Q 0
  famR : Promised R 4
  badP : ¬P none
  badQ : ¬Q none
  badR : ¬R none

def Live (g : Game) (x y z : Slot) (ab ac bc : Bool) : Prop :=
  ∃ (i : Carried x.layout) (j : Carried y.layout) (k : Carried z.layout) (s : Clocks),
    PairTurn g.f g.P ab (markCounts (view i false) x.l) (markCounts (view j false) y.l) s.ab ∧
    PairTurn g.f g.Q ac (markCounts (view i true) x.r) (markCounts (view k false) z.l) s.ac ∧
    PairTurn g.f g.R bc (markCounts (view j true) y.r) (markCounts (view k true) z.r) s.bc

def Local {ι : Type} (f : ℕ→ℕ) (lb : Bool) (lk : ℕ) (lh : List ℕ)
    (rb : Bool) (rk : ℕ) (rh : List ℕ) (x : Slot) (r : HeaderReader) (d : ι → Opened) : Prop :=
  ∀ (L : Observer V f lb lk lh) (R : Observer V f rb rk rh)
    (i : Carried x.layout) (a b floor : ℕ),
    L.win x.l (view i false) a → R.win x.r (view i true) b →
    ∃ t, Issued L R r (d t).plans (d t).l (d t).r floor

private theorem flipL {A B : Type} (f : ℕ→ℕ) (P : Pay A B) (p : Script A) (q : Script B)
    (a b : List ℕ) (r : Bool) (n : ℕ) :
    PairTurn f P true (markCounts (signal r p) a) (markCounts q b) n ↔
    PairTurn f P (!r) (markCounts p a) (markCounts q b) n := by cases r <;> rfl

private theorem flipR {A B : Type} (f : ℕ→ℕ) (P : Pay A B) (p : Script A) (q : Script B)
    (a b : List ℕ) (r : Bool) (n : ℕ) :
    PairTurn f P false (markCounts p a) (markCounts (signal r q) b) n ↔
    PairTurn f P r (markCounts p a) (markCounts q b) n := by cases r <;> rfl

private def ceiling (s : Clocks) := max s.ab (max s.ac s.bc)

theorem playA {ι : Type} (g : Game) {x y z bc} (r : HeaderReader) (d : ι→Opened)
    (move : Local g.f false 0 y.l false 0 z.l x r d) (h : Live g x y z true true bc) :
    ∃ t, Live g (d t).slot y z (!(r.reads false)) (!(r.reads true)) bc := by
  obtain ⟨i,j,k,s,hp,hq,hr⟩ := h
  obtain ⟨t,p,pk,_,lp,lq⟩ := move
    (leftObserver _ _ _ g.famP g.badP (view j false) y.l)
    (leftObserver _ _ _ g.famQ g.badQ (view k false) z.l)
    i s.ab s.ac (ceiling s) hp hq
  exact ⟨t,⟨p,pk⟩,j,k,⟨p.value,p.value,s.bc⟩,(flipL ..).mp lp,(flipL ..).mp lq,hr⟩

theorem playB {ι : Type} (g : Game) {x y z ac} (r : HeaderReader) (d : ι→Opened)
    (move : Local g.f true 0 x.l false 4 z.r y r d) (h : Live g x y z false ac true) :
    ∃ t, Live g x (d t).slot z (r.reads false) ac (!(r.reads true)) := by
  obtain ⟨i,j,k,s,hp,hq,hr⟩ := h
  obtain ⟨t,p,pk,_,lp,lr⟩ := move
    (rightObserver _ _ _ g.famP g.badP (view i false) x.l)
    (leftObserver _ _ _ g.famR g.badR (view k true) z.r)
    j s.ab s.bc (ceiling s) hp hr
  exact ⟨t,i,⟨p,pk⟩,k,⟨p.value,s.ac,p.value⟩,(flipR ..).mp lp,hq,(flipL ..).mp lr⟩

theorem playC {ι : Type} (g : Game) {x y z ab} (r : HeaderReader) (d : ι→Opened)
    (move : Local g.f true 0 x.r true 4 y.r z r d) (h : Live g x y z ab false false) :
    ∃ t, Live g x y (d t).slot ab (r.reads false) (r.reads true) := by
  obtain ⟨i,j,k,s,hp,hq,hr⟩ := h
  obtain ⟨t,p,pk,_,lq,lr⟩ := move
    (rightObserver _ _ _ g.famQ g.badQ (view i true) x.r)
    (rightObserver _ _ _ g.famR g.badR (view j true) y.r)
    k s.ac s.bc (ceiling s) hq hr
  exact ⟨t,i,j,⟨p,pk⟩,⟨s.ab,p.value,p.value⟩,hp,(flipR ..).mp lq,(flipR ..).mp lr⟩

end W19GlobalTurns
