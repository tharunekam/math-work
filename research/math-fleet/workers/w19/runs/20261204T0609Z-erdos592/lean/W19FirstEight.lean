/- SPDX-License-Identifier: Apache-2.0
Reach C's first unbounded gate from the three recorded original games.
The eight physical leaves share only values purchased in the active views.
-/
import W19GlobalTurns
namespace W19FirstEight
open W19ControlShape W19PlainFinish W19CursorTransfer W19PredictedHeader W19LateCursorStack
  W19LocalChoice W19RecordedRoute W19PrefixLive W19FixedOpenings W19GlobalTurns

def a (xs : List HeaderReader) : Opened := ⟨[xs,[T],[T]],[2,1,3],[2,1,3]⟩
def b (xs : List HeaderReader) : Opened := ⟨[xs,[S],[T]],[2,0,1],[2,1,3]⟩
def c (xs : List HeaderReader) : Opened := ⟨[xs,[],[T]],[2,0,1],[2,0,1]⟩

def fixed (d : Opened) (_ : Unit) := d

theorem headerRoute {f lb lk lh rb rk rh d} (hf : StrictMono f)
    (x : Opened) (r : HeaderReader) (ps : Plans) (p : Route d 0)
    (hs : seek 0 x.plans=some (d,r,ps))
    (gl : Guarded p false lb lk lh x.l r) (gr : Guarded p true rb rk rh x.r r) :
    Local f lb lk lh rb rk rh x.slot (lastTag p r)
      (fixed ⟨frames p ps,history p false r x.l,history p true r x.r⟩) := by
  intro L R i ha hb floor hl hr
  have found := (congrArg (seek 0) i.property).trans hs
  exact ⟨(),issue hf (descend hf p gl gr (resume hf L R i.val found ha hb floor hl hr))⟩

theorem nextLeaf {f lb lk lh rb rk rh} (hf : StrictMono f)
    (x : Opened) (r : HeaderReader) (ps : Plans) (hs : seek 0 x.plans=some (0,r,ps)) :
    Local f lb lk lh rb rk rh x.slot r (fixed ⟨ps,x.l,x.r⟩) :=
  headerRoute hf x r ps .stay hs trivial trivial

theorem firstEight (g : Game) (h : Live g initial initial initial true true true) :
    Live g (a [T]).slot (b [S]).slot (c []).slot false false false := by
  obtain ⟨_,h1⟩ := playA g T (fixed (a [T,T,T]))
    (fun L R _ u v f hl hr => ⟨(),openA g.mono L R u v f hl hr⟩) h
  obtain ⟨_,h2⟩ := playB g T (fixed (b [T,S,S]))
    (fun L R _ u v f hl hr => ⟨(),openB g.mono L R u v f hl hr⟩) h1
  obtain ⟨_,h3⟩ := playC g T (fixed (c [T]))
    (fun L R _ u v f hl hr => ⟨(),openC g.mono L R u v f hl hr⟩) h2
  obtain ⟨_,h4⟩ := playA g T (fixed (a [T,T]))
    (nextLeaf g.mono (a [T,T,T]) T _ rfl) h3
  obtain ⟨_,h5⟩ := playB g T (fixed (b [S,S]))
    (nextLeaf g.mono (b [T,S,S]) T _ rfl) h4
  obtain ⟨_,h6⟩ := playC g T (fixed (c []))
    (nextLeaf g.mono (c [T]) T _ rfl) h5
  obtain ⟨_,h7⟩ := playA g T (fixed (a [T]))
    (nextLeaf g.mono (a [T,T]) T _ rfl) h6
  obtain ⟨_,h8⟩ := playB g S (fixed (b [S]))
    (nextLeaf g.mono (b [S,S]) S _ rfl) h7
  exact h8

end W19FirstEight
