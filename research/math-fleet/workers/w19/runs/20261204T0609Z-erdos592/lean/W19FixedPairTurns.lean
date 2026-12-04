/- SPDX-License-Identifier: Apache-2.0
A game whose accepted traces have a given complete pair of records can use
those records at a newly reached choice, even when its other endpoint is idle.
Every selected digit still comes from a genuine winning successor.
-/
import W19FamilyReduction
namespace W19FixedPairTurns
open W19PlainFinish W19CursorTransfer W19RecordedChoice W19ControlShape W19PredictedHeader
  W19LateControlDigits W19LocalChoice W19PrefixLive W19GlobalTurns W19FamilyReduction
  W19LateBranchRules W19ShapeCodec W19ClockTraps W19FirstEight W19RecordedRoute

structure Fixed (k : ℕ) where
  f : ℕ→ℕ
  mono : StrictMono f
  pay : Pay V V
  only : Singleton pay k
  bad : ¬pay none

def left {k} (g : Fixed k) (other : W19PlainFinish.Script V) (o : List ℕ) :
    Observer V g.f false 0 (rightDigits k) where
  win past p a := PairTurn g.f g.pay true (markCounts p past) (markCounts other o) a
  build past := fun t a ht => leftTurnBuilder g.f g.pay g.bad (markCounts other o)
    (fun n => markCounts (t n) past) a ht
  ask past t a h := by
    obtain ⟨n,hn⟩ := h
    obtain ⟨x,⟨ns,y⟩,b,l,r,_,hp,_,_,_,_⟩ :=
      leftChoiceWitness g.f g.pay g.bad (t n) (markCounts other o) past n a hn
    obtain ⟨hx,_⟩ := g.only _ _ _ _ _ hp
    refine ⟨n,hn,k,l.filterMap countEvent,[],Nat.zero_le _,?_,by simp [digits]⟩
    change (past++[n])++l.filterMap countEvent=leftDigits k
    simpa only [List.append_assoc,List.singleton_append] using hx

def right {k} (g : Fixed k) (other : W19PlainFinish.Script V) (o : List ℕ) :
    Observer V g.f true 0 (leftDigits k) where
  win past q a := PairTurn g.f g.pay false (markCounts other o) (markCounts q past) a
  build past := fun t a ht => rightTurnBuilder g.f g.pay g.bad (markCounts other o)
    (fun n => markCounts (t n) past) a ht
  ask past t a h := by
    obtain ⟨n,hn⟩ := h
    obtain ⟨⟨ns,x⟩,y,b,l,r,_,hp,_,_,_,_⟩ :=
      rightChoiceWitness g.f g.pay g.bad (markCounts other o) (t n) past n a hn
    obtain ⟨_,hy⟩ := g.only _ _ _ _ _ hp
    refine ⟨n,hn,k,r.filterMap countEvent,[],Nat.zero_le _,?_,by simp [digits]⟩
    change (past++[n])++r.filterMap countEvent=rightDigits k
    simpa only [List.append_assoc,List.singleton_append] using hy

theorem pin {k v : ℕ} (b : Bool) (t : List ℕ) (h : digits b k++t=digits b v) : k=v := by
  cases b with
  | false => have e := left_at_last (k:=v) (n:=k+1) (future:=t) h; omega
  | true => have e := right_at_last (k:=v) (m:=k+5) (future:=t) h; omega

theorem guardedValue {k past b n} (h : 0<n) (hh : ∃ s, past++(n-1)::s=digits b k) :
    Guard b 0 (digits (!b) k) past true n := by
  refine ⟨h,?_⟩
  intro v t _ eq
  obtain rfl := pin (!b) t eq
  exact hh

def Holds {k} (g : Fixed k) (x y z : Slot) (ab ac bc : Bool) : Prop :=
  ∃ (i : Carried x.layout) (j : Carried y.layout) (o : Carried z.layout) (s : Clocks),
    PairTurn g.f g.pay ab (markCounts (view i false) x.l) (markCounts (view j false) y.l) s.ab ∧
    PairTurn g.f g.pay ac (markCounts (view i true) x.r) (markCounts (view o false) z.l) s.ac ∧
    PairTurn g.f g.pay bc (markCounts (view j true) y.r) (markCounts (view o true) z.r) s.bc

private theorem leftCut {f P} (p q : W19PlainFinish.Script V)
    (a b : List ℕ) (r : Bool) (n : ℕ) :
    PairTurn f P true (markCounts (signal r p) a) (markCounts q b) n ↔
    PairTurn f P (!r) (markCounts p a) (markCounts q b) n := by cases r <;> rfl

private theorem rightCut {f P} (p q : W19PlainFinish.Script V)
    (a b : List ℕ) (r : Bool) (n : ℕ) :
    PairTurn f P false (markCounts p a) (markCounts (signal r q) b) n ↔
    PairTurn f P r (markCounts p a) (markCounts q b) n := by cases r <;> rfl

theorem stepA {k} (g : Fixed k) {x y z bc} (r : HeaderReader) (d : Opened)
    (move : Local g.f false 0 (rightDigits k) false 0 (rightDigits k) x r (fixed d))
    (h : Holds g x y z true true bc) :
    Holds g d.slot y z (!(r.reads false)) (!(r.reads true)) bc := by
  obtain ⟨i,j,o,s,hp,hq,hr⟩ := h
  obtain ⟨_,p,pk,_,lp,lq⟩ := move (left g (view j false) y.l) (left g (view o false) z.l)
    i s.ab s.ac (max s.ab (max s.ac s.bc)) hp hq
  exact ⟨⟨p,pk⟩,j,o,⟨p.value,p.value,s.bc⟩,(leftCut ..).mp lp,(leftCut ..).mp lq,hr⟩

theorem stepB {k} (g : Fixed k) {x y z ac} (r : HeaderReader) (d : Opened)
    (move : Local g.f true 0 (leftDigits k) false 0 (rightDigits k) y r (fixed d))
    (h : Holds g x y z false ac true) :
    Holds g x d.slot z (r.reads false) ac (!(r.reads true)) := by
  obtain ⟨i,j,o,s,hp,hq,hr⟩ := h
  obtain ⟨_,p,pk,_,lp,lr⟩ := move (right g (view i false) x.l) (left g (view o true) z.r)
    j s.ab s.bc (max s.ab (max s.ac s.bc)) hp hr
  exact ⟨i,⟨p,pk⟩,o,⟨p.value,s.ac,p.value⟩,(rightCut ..).mp lp,hq,(leftCut ..).mp lr⟩

theorem stepC {k} (g : Fixed k) {x y z ab} (r : HeaderReader) (d : Opened)
    (move : Local g.f true 0 (leftDigits k) true 0 (leftDigits k) z r (fixed d))
    (h : Holds g x y z ab false false) :
    Holds g x y d.slot ab (r.reads false) (r.reads true) := by
  obtain ⟨i,j,o,s,hp,hq,hr⟩ := h
  obtain ⟨_,p,pk,_,lq,lr⟩ := move (right g (view i true) x.r) (right g (view j true) y.r)
    o s.ac s.bc (max s.ab (max s.ac s.bc)) hq hr
  exact ⟨i,j,⟨p,pk⟩,⟨s.ab,p.value,p.value⟩,hp,(rightCut ..).mp lq,(rightCut ..).mp lr⟩

end W19FixedPairTurns
