/- SPDX-License-Identifier: Apache-2.0
On the ninth physical mark C learns both final right quotas. They determine
the complete C header while the AB parameter is still absent from this state.
-/
import W19FinalGate

namespace W19CDiscloses
open W19PlainFinish W19CursorTransfer W19PredictedHeader W19LateCursorStack W19LocalChoice
  W19LateControlDigits W19RecordedRoute W19PrefixLive W19FixedOpenings W19GlobalTurns
  W19FirstEight W19FinalGate W19LateTailReplay

def cLate (v r : ℕ) (ahead : List HeaderReader) : Opened :=
  ⟨[ahead ++ row r v,[],[]],rightDigits v,rightDigits (r+4)⟩

private def secondSuper : Route 2 1 := .down T [] .stay

private theorem guarded (side : Bool) (K : ℕ) (other : List ℕ) :
    Guarded secondSuper side true K other [2,0,1] T := by
  cases side <;> exact ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

theorem ninth {f : ℕ → ℕ} (hf : StrictMono f) (lp rp : List ℕ) :
    Local f true 0 lp true 4 rp (c []).slot S
      (fun vr : ℕ×ℕ => cLate vr.1 vr.2 [S,S,S,T,T,T,T,T]) := by
  intro L R i ha hb floor hl hr
  have found : seek 0 (pending i.val.stack)=some (2,T,[[]]) := by rw [i.property]; rfl
  have ready : Front L R 1 T [[],[]] [2,0,1,0] [2,0,1,0] floor :=
    descend hf secondSuper (guarded false 0 lp) (guarded true 4 rp)
      (resume hf L R i.val found ha hb floor hl hr)
  obtain ⟨n,m,ls,rs,el,er,place⟩ := openLast hf ready
  obtain ⟨v,_,rfl,rfl⟩ := newRight el
  obtain ⟨w,hw,rfl,rfl⟩ := newRight er
  obtain ⟨r,rfl⟩ : ∃ r, w=r+4 := ⟨w-4,by omega⟩
  refine ⟨(v,r),place S ([S,S,S,T,T,T,T,T] ++ row r v) ?_ ?_⟩ <;>
    simp [prependCounts,countRow,S,T,HeaderReader.reads]

theorem firstNine (g : Game) (h : Live g initial initial initial true true true) :
    ∃ v r, Live g (a [T]).slot (b [S]).slot (cLate v r [S,S,S,T,T,T,T,T]).slot
      false false true := by
  obtain ⟨⟨v,r⟩,endState⟩ := playC g S _ (ninth g.mono _ _) (firstEight g h)
  exact ⟨v,r,endState⟩

end W19CDiscloses
