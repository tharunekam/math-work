/- SPDX-License-Identifier: Apache-2.0
At B's final mixed-role header the AB right view discloses u. Its BC left view
must match C's recorded right history, even when the AB disclosure is unrelated.
-/
import W19MixedOpenings

namespace W19BDiscloses
open W19PlainFinish W19CursorTransfer W19PredictedHeader W19LateCursorStack W19LocalChoice
  W19LateControlDigits W19RecordedRoute W19PrefixLive W19FixedOpenings W19GlobalTurns
  W19FirstEight W19FinalGate W19LateTailReplay W19CDiscloses W19MixedOpenings

def bLate (u r : ℕ) (ahead : List HeaderReader) : Opened :=
  ⟨[ahead ++ row r u,[],[]],rightDigits u,leftDigits (r+4)⟩

theorem eighteenth {f : ℕ → ℕ} (hf : StrictMono f) (lp : List ℕ) (r : ℕ) :
    Local f true 0 lp false 4 (rightDigits (r+4)) bGate.slot T
      (fun u => bLate u r [T,T,T,T]) := by
  intro L R i ha hb floor hl hr
  have found : seek 0 (pending i.val.stack)=some (1,T,[[],[]]) := by rw [i.property]; rfl
  have ready := resume hf L R i.val found ha hb floor hl hr
  obtain ⟨n,m,ls,rs,el,er,place⟩ := openLast hf ready
  obtain ⟨u,_,rfl,rfl⟩ := newRight el
  obtain ⟨rfl,rfl⟩ := existingLeft er
  refine ⟨u,place T ([T,T,T,T] ++ row r u) ?_ ?_⟩ <;>
    simp [prependCounts,countRow,T,HeaderReader.reads]

theorem atEighteen (g : Game) (h : Live g initial initial initial true true true) :
    ∃ u v r, Live g (a [T]).slot (bLate u r [T,T,T,T]).slot (cLate v r [T,T,T,T]).slot
      true true false := by
  obtain ⟨v,r,h9⟩ := firstNine g h
  obtain ⟨u,h18⟩ := playB g T _ (eighteenth g.mono _ r) (throughSeventeen g v r h9)
  exact ⟨u,v,r,h18⟩

end W19BDiscloses
