/- SPDX-License-Identifier: Apache-2.0
Complete the 31 physical cuts from three original winning pairs. At the
last gate A can determine both of its left counts from right histories
that C and B have already produced in actual play.
-/
import W19BDiscloses

namespace W19CompletePrefix
open W19PlainFinish W19CursorTransfer W19PredictedHeader W19LateCursorStack W19LocalChoice
  W19LateControlDigits W19RecordedRoute W19PrefixLive W19FixedOpenings W19GlobalTurns
  W19FirstEight W19FinalGate W19LateTailReplay W19CDiscloses W19BDiscloses

def aMid (xs : List HeaderReader) : Opened := ⟨[xs,[],[T]],[2,1,3,1],[2,1,3,1]⟩
def aGate : Opened := ⟨[[],[T],[]],[2,1,3,1,1,0],[2,1,3,1,1,0]⟩
def aLate (u v : ℕ) : Opened := ⟨[row v u,[],[]],leftDigits u,leftDigits v⟩

theorem twentySecond {f : ℕ → ℕ} (hf : StrictMono f) (lp rp : List ℕ) :
    Local f false 0 lp false 0 rp (a []).slot T (fixed (aMid [T])) := by
  let p : Route 1 0 := .down T [T] .stay
  apply headerRoute hf (a []) T [[],[T]] p rfl <;>
    exact ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

theorem twentyEighth {f : ℕ → ℕ} (hf : StrictMono f) (lp rp : List ℕ) :
    Local f false 0 lp false 0 rp (aMid []).slot T (fixed aGate) := by
  let p : Route 2 0 := .down T [T] (.down T [] .stay)
  apply headerRoute hf (aMid []) T [[]] p rfl <;>
    exact ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

theorem thirtyFirst {f : ℕ → ℕ} (hf : StrictMono f) (u v : ℕ) :
    Local f false 0 (rightDigits u) false 0 (rightDigits v) aGate.slot T
      (fixed (aLate u v)) := by
  intro L R i ha hb floor hl hr
  have found : seek 0 (pending i.val.stack)=some (1,T,[[],[]]) := by rw [i.property]; rfl
  have ready := resume hf L R i.val found ha hb floor hl hr
  obtain ⟨n,m,ls,rs,el,er,place⟩ := openLast hf ready
  obtain ⟨rfl,rfl⟩ := existingLeft el
  obtain ⟨rfl,rfl⟩ := existingLeft er
  refine ⟨(),place T (row v u) ?_ ?_⟩ <;>
    simp [prependCounts,countRow,T,HeaderReader.reads]

theorem finishPrefix (g : Game) (u v r : ℕ)
    (h : Live g (a [T]).slot (bLate u r [T,T,T,T]).slot (cLate v r [T,T,T,T]).slot true true false) :
    Live g (aLate u v).slot (bLate u r []).slot (cLate v r []).slot false false false := by
  obtain ⟨_,h19⟩ := playA g T (fixed (a [])) (nextLeaf g.mono (a [T]) T _ rfl) h
  obtain ⟨_,h20⟩ := playC g T (fixed (cLate v r [T,T,T]))
    (nextLeaf g.mono (cLate v r [T,T,T,T]) T _ rfl) h19
  obtain ⟨_,h21⟩ := playB g T (fixed (bLate u r [T,T,T]))
    (nextLeaf g.mono (bLate u r [T,T,T,T]) T _ rfl) h20
  obtain ⟨_,h22⟩ := playA g T _ (twentySecond g.mono _ _) h21
  obtain ⟨_,h23⟩ := playC g T (fixed (cLate v r [T,T]))
    (nextLeaf g.mono (cLate v r [T,T,T]) T _ rfl) h22
  obtain ⟨_,h24⟩ := playB g T (fixed (bLate u r [T,T]))
    (nextLeaf g.mono (bLate u r [T,T,T]) T _ rfl) h23
  obtain ⟨_,h25⟩ := playA g T (fixed (aMid [])) (nextLeaf g.mono (aMid [T]) T _ rfl) h24
  obtain ⟨_,h26⟩ := playC g T (fixed (cLate v r [T]))
    (nextLeaf g.mono (cLate v r [T,T]) T _ rfl) h25
  obtain ⟨_,h27⟩ := playB g T (fixed (bLate u r [T]))
    (nextLeaf g.mono (bLate u r [T,T]) T _ rfl) h26
  obtain ⟨_,h28⟩ := playA g T _ (twentyEighth g.mono _ _) h27
  obtain ⟨_,h29⟩ := playC g T (fixed (cLate v r []))
    (nextLeaf g.mono (cLate v r [T]) T _ rfl) h28
  obtain ⟨_,h30⟩ := playB g T (fixed (bLate u r []))
    (nextLeaf g.mono (bLate u r [T]) T _ rfl) h29
  obtain ⟨_,h31⟩ := playA g T _ (thirtyFirst g.mono u v) h30
  exact h31

theorem allCuts (g : Game) (h : Live g initial initial initial true true true) :
    ∃ u v r, Live g (aLate u v).slot (bLate u r []).slot (cLate v r []).slot false false false := by
  obtain ⟨u,v,r,hh⟩ := atEighteen g h
  exact ⟨u,v,r,finishPrefix g u v r hh⟩

end W19CompletePrefix
