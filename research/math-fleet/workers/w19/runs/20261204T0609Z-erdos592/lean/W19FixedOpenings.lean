/- SPDX-License-Identifier: Apache-2.0
The first three local openings in the independent late-quota family. A plays
left in both incident games, B plays right/left, and C plays right in both.
-/
import W19PrefixLive

namespace W19FixedOpenings
open W19ControlShape W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19LateCursorStack W19LocalChoice W19RecordedOpening W19RecordedRoute W19PrefixLive

abbrev T := HeaderReader.both
abbrev S := HeaderReader.second

def initialA : Route 2 0 := .down T [T] (.down T [T,T,T] .stay)
def initialB : Route 2 0 := .down T [S] (.down T [T,S,S] .stay)
def initialC : Route 2 0 := .down T [] (.down T [T] .stay)

private theorem twoGuardsA (side : Bool) (K : ℕ) (other : List ℕ) :
    Guarded initialA side false K other [2] T := by
  cases side <;> exact
    ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

private theorem twoGuardsB (side : Bool) (K : ℕ) (other : List ℕ) :
    Guarded initialB side (!side) K other [2] T := by
  cases side <;> exact
    ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

private theorem twoGuardsC (side : Bool) (K : ℕ) (other : List ℕ) :
    Guarded initialC side true K other [2] T := by
  cases side <;> exact
    ⟨⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,⟨by decide,fun _ _ _ _ => ⟨_,rfl⟩⟩,trivial⟩

theorem openA {f : ℕ→ℕ} (hf : StrictMono f) {lk lh rk rh}
    (L : Observer (Value 3) f false lk lh) (R : Observer (Value 3) f false rk rh)
    (a b floor : ℕ) (hl : L.win [] (root 2) a) (hr : R.win [] (root 2) b) :
    Issued L R T [[T,T,T],[T],[T]] [2,1,3] [2,1,3] floor :=
  issue hf (descend hf initialA (twoGuardsA false lk lh) (twoGuardsA true rk rh)
    (roots hf L R a b floor hl hr))

theorem openB {f : ℕ→ℕ} (hf : StrictMono f) {lk lh rk rh}
    (L : Observer (Value 3) f true lk lh) (R : Observer (Value 3) f false rk rh)
    (a b floor : ℕ) (hl : L.win [] (root 2) a) (hr : R.win [] (root 2) b) :
    Issued L R T [[T,S,S],[S],[T]] [2,0,1] [2,1,3] floor :=
  issue hf (descend hf initialB (twoGuardsB false lk lh) (twoGuardsB true rk rh)
    (roots hf L R a b floor hl hr))

theorem openC {f : ℕ→ℕ} (hf : StrictMono f) {lk lh rk rh}
    (L : Observer (Value 3) f true lk lh) (R : Observer (Value 3) f true rk rh)
    (a b floor : ℕ) (hl : L.win [] (root 2) a) (hr : R.win [] (root 2) b) :
    Issued L R T [[T],[],[T]] [2,0,1] [2,0,1] floor :=
  issue hf (descend hf initialC (twoGuardsC false lk lh) (twoGuardsC true rk rh)
    (roots hf L R a b floor hl hr))

end W19FixedOpenings
