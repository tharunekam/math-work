/- SPDX-License-Identifier: Apache-2.0
B opens two headers in which AB contributes zero retained children. The genuine
AB residue remains present while every exclusive child belongs to BC.
-/
import W19CDiscloses

namespace W19MixedOpenings
open W19PlainFinish W19CursorTransfer W19PredictedHeader W19LateCursorStack W19LocalChoice
  W19LateControlDigits W19RecordedRoute W19PrefixLive W19FixedOpenings W19GlobalTurns
  W19FirstEight W19FinalGate W19LateTailReplay W19CDiscloses

def bMid (xs : List HeaderReader) : Opened := ⟨[xs,[],[T]],[2,0,1],[2,1,3,1]⟩
def bGate : Opened := ⟨[[],[T],[]],[2,0,1,0],[2,1,3,1,1,0]⟩

theorem twelfth {f : ℕ → ℕ} (hf : StrictMono f) (lp rp : List ℕ) :
    Local f true 0 lp false 4 rp (b []).slot S (fixed (bMid [S])) := by
  let p : Route 1 0 := .down S [S] .stay
  apply headerRoute hf (b []) S [[],[T]] p rfl
  · exact ⟨rfl,trivial⟩
  · exact ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

theorem sixteenth {f : ℕ → ℕ} (hf : StrictMono f) (lp rp : List ℕ) :
    Local f true 0 lp false 4 rp (bMid []).slot S (fixed bGate) := by
  let p : Route 2 0 := .down S [T] (.down S [] .stay)
  apply headerRoute hf (bMid []) T [[]] p rfl
  · exact ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,rfl,trivial⟩
  · exact ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

theorem throughSeventeen (g : Game) (v r : ℕ)
    (h : Live g (a [T]).slot (b [S]).slot (cLate v r [S,S,S,T,T,T,T,T]).slot false false true) :
    Live g (a [T]).slot bGate.slot (cLate v r [T,T,T,T]).slot false true true := by
  obtain ⟨_,h10⟩ := playB g S (fixed (b [])) (nextLeaf g.mono (b [S]) S _ rfl) h
  obtain ⟨_,h11⟩ := playC g S (fixed (cLate v r [S,S,T,T,T,T,T]))
    (nextLeaf g.mono (cLate v r [S,S,S,T,T,T,T,T]) S _ rfl) h10
  obtain ⟨_,h12⟩ := playB g S _ (twelfth g.mono _ _) h11
  obtain ⟨_,h13⟩ := playC g S (fixed (cLate v r [S,T,T,T,T,T]))
    (nextLeaf g.mono (cLate v r [S,S,T,T,T,T,T]) S _ rfl) h12
  obtain ⟨_,h14⟩ := playB g S (fixed (bMid [])) (nextLeaf g.mono (bMid [S]) S _ rfl) h13
  obtain ⟨_,h15⟩ := playC g S (fixed (cLate v r [T,T,T,T,T]))
    (nextLeaf g.mono (cLate v r [S,T,T,T,T,T]) S _ rfl) h14
  obtain ⟨_,h16⟩ := playB g S _ (sixteenth g.mono _ _) h15
  obtain ⟨_,h17⟩ := playC g T (fixed (cLate v r [T,T,T,T]))
    (nextLeaf g.mono (cLate v r [T,T,T,T,T]) T _ rfl) h16
  exact h17

end W19MixedOpenings
