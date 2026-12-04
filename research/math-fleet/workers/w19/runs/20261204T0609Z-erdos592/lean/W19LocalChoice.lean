/- SPDX-License-Identifier: Apache-2.0
Two actual real-game observer adapters for one owner in a recorded pair.
Visible Architect replies are elected from live children and must have a
terminal continuation consistent with both exact previously seen histories.
-/
import W19LateBranchRules
namespace W19LocalChoice
open W19PlainFinish W19PlainFinish.Script W19MarkedCuts W19ShapeCodec W19RecordedChoice
  W19LateControlDigits W19LateBranchRules W19CursorTransfer

def digits (right : Bool) (k : ℕ) := if right then rightDigits k else leftDigits k

def Possible (right : Bool) (K : ℕ) (own other : List ℕ) : Prop :=
  ∃ k l r, K≤k ∧ own++l=digits right k ∧ other++r=digits (!right) k

structure Observer (A : Type) (f : ℕ → ℕ) (right : Bool) (K : ℕ) (other : List ℕ) where
  win : List ℕ → Script A → ℕ → Prop
  build : ∀ ns, BuilderStep f (win ns)
  ask : ∀ past (t : ℕ → Script A) a, win past (.architect t) a →
    ∃ n, win (past++[n]) (t n) a ∧ Possible right K (past++[n]) other

def leftObserver {A B : Type} (f : ℕ → ℕ) (P : Pay A B) (K : ℕ)
    (fam : Promised P K) (bad : ¬P none) (q : Script B) (pastB : List ℕ) :
    Observer A f false K pastB where
  win past p a := PairTurn f P true (markCounts p past) (markCounts q pastB) a
  build past := fun t a ht => leftTurnBuilder f P bad (markCounts q pastB)
    (fun n => markCounts (t n) past) a ht
  ask past t a h := by
    obtain ⟨n,hn⟩ := h
    obtain ⟨x,⟨ns,y⟩,b,l,r,_,hp,_,hr,_,_⟩ :=
      leftChoiceWitness f P bad (t n) (markCounts q pastB) past n a hn
    obtain ⟨k,hk,hx,hy⟩ := fam _ _ _ _ _ hp
    have his := (readCountHistory q pastB hr).2
    refine ⟨n,hn,k,l.filterMap countEvent,r.filterMap countEvent,hk,?_,his.symm.trans hy⟩
    change (past++[n])++l.filterMap countEvent=leftDigits k
    simpa only [List.append_assoc,List.singleton_append] using hx

def rightObserver {A B : Type} (f : ℕ → ℕ) (P : Pay A B) (K : ℕ)
    (fam : Promised P K) (bad : ¬P none) (p : Script A) (pastA : List ℕ) :
    Observer B f true K pastA where
  win past q a := PairTurn f P false (markCounts p pastA) (markCounts q past) a
  build past := fun t a ht => rightTurnBuilder f P bad (markCounts p pastA)
    (fun n => markCounts (t n) past) a ht
  ask past t a h := by
    obtain ⟨n,hn⟩ := h
    obtain ⟨⟨ns,x⟩,y,b,l,r,_,hp,hl,_,_,_⟩ :=
      rightChoiceWitness f P bad (markCounts p pastA) (t n) past n a hn
    obtain ⟨k,hk,hx,hy⟩ := fam _ _ _ _ _ hp
    have his := (readCountHistory p pastA hl).2
    refine ⟨n,hn,k,r.filterMap countEvent,l.filterMap countEvent,hk,?_,his.symm.trans hx⟩
    change (past++[n])++r.filterMap countEvent=rightDigits k
    simpa only [List.append_assoc,List.singleton_append] using hy

/-- A prefix numeral fixed by every relevant complete history cannot be
changed by any winning Architect child. It is valid to apply this after
the presently active game elects its own witness. -/
theorem determined {right : Bool} {K actual want : ℕ} {past other : List ℕ}
    (h : Possible right K (past++[actual]) other)
    (only : ∀ k l, K≤k → other++l=digits (!right) k →
      ∃ t, past++want::t=digits right k) : actual=want := by
  obtain ⟨k,l,r,hk,ha,hb⟩ := h
  obtain ⟨t,ht⟩ := only k r hk hb
  have e : past++actual::l=past++want::t := by
    simpa only [List.append_assoc,List.singleton_append] using ha.trans ht.symm
  exact (List.cons.inj (List.append_cancel_left e)).1

theorem force {A : Type} {f} {right K other} (o : Observer A f right K other)
    (past : List ℕ) (t : ℕ → Script A) (a want : ℕ) (h : o.win past (.architect t) a)
    (only : ∀ k l, K≤k → other++l=digits (!right) k → ∃ s, past++want::s=digits right k) :
    o.win (past++[want]) (t want) a := by
  obtain ⟨n,hn,ok⟩ := o.ask past t a h
  exact determined ok only ▸ hn

end W19LocalChoice
