/- SPDX-License-Identifier: Apache-2.0
An arbitrary fixed pair of complete rank-three Architect records. The
actual winning-child witness determines the next visible digit at a reached
prefix. No structural restriction is imposed on the two lists in this lemma.
-/
import W19FamilyReduction
namespace W19ExactChoices
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19RecordedChoice W19ShapeCodec
  W19GlobalTurns W19LateBranchRules W19FamilyReduction

def Matches (whole past : List ℕ) (n : ℕ) : Bool :=
  decide (past++n::whole.drop (past.length+1)=whole)

theorem determined {whole past : List ℕ} {n m : ℕ} (h : Matches whole past m=true)
    (hs : ∃ s, past++n::s=whole) : n=m := by
  obtain ⟨s,hs⟩ := hs
  have hh := of_decide_eq_true h
  exact (List.cons.inj (List.append_cancel_left (hs.trans hh.symm))).1

structure Lens (A : Type) (f : ℕ→ℕ) (record : List ℕ) where
  win : List ℕ → Script A → ℕ → Prop
  build : ∀ past, BuilderStep f (win past)
  choose : ∀ past n, Matches record past n=true → ∀ (t : ℕ → Script A) a,
    win past (.architect t) a → win (past++[n]) (t n) a

structure Family where
  f : ℕ→ℕ
  mono : StrictMono f
  leftRecord : List ℕ
  rightRecord : List ℕ
  pay : Pay V V
  bad : ¬pay none
  supported : ∀ ls x rs y b, pay (some ((ls,x),(rs,y),b)) →
    ls=leftRecord ∧ rs=rightRecord

def left (g : Family) (q : Script V) (rs : List ℕ) : Lens V g.f g.leftRecord where
  win ls p a := PairTurn g.f g.pay true (markCounts p ls) (markCounts q rs) a
  build past := fun t a h => leftTurnBuilder g.f g.pay g.bad (markCounts q rs)
    (fun n => markCounts (t n) past) a h
  choose past n hm t a h := by
    obtain ⟨m,hh⟩ := h
    obtain ⟨x,⟨_,y⟩,b,l,_,_,hxy,_,_,_,_⟩ :=
      leftChoiceWitness g.f g.pay g.bad (t m) (markCounts q rs) past m a hh
    have hm' := determined hm ⟨l.filterMap countEvent,(g.supported _ _ _ _ _ hxy).1⟩
    exact hm' ▸ hh

def right (g : Family) (p : Script V) (ls : List ℕ) : Lens V g.f g.rightRecord where
  win rs q a := PairTurn g.f g.pay false (markCounts p ls) (markCounts q rs) a
  build past := fun t a h => rightTurnBuilder g.f g.pay g.bad (markCounts p ls)
    (fun n => markCounts (t n) past) a h
  choose past n hm t a h := by
    obtain ⟨m,hh⟩ := h
    obtain ⟨⟨_,x⟩,y,b,_,r,_,hxy,_,_,_,_⟩ :=
      rightChoiceWitness g.f g.pay g.bad (markCounts p ls) (t m) past m a hh
    have hm' := determined hm ⟨r.filterMap countEvent,(g.supported _ _ _ _ _ hxy).2⟩
    exact hm' ▸ hh

end W19ExactChoices
