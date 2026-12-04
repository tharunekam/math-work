/- SPDX-License-Identifier: Apache-2.0
A single-lane span ending in a shared leaf is heard with all its heights
by the visible lane and with their maximum by the other lane.
-/
import W19HeardPivot
namespace W19SharedLeafSpan
open W19PredictedHeader W19AlignedPhysicalTrees W19LeafTape

def span (r : HeaderReader) (p : List Height) (j : Height) (post : Tape) : Tape :=
  paint p r++(j,.both)::post

theorem heights (r : HeaderReader) (p : List Height) (j : Height) (post : Tape) :
    (span r p j post).map Prod.fst=p++j::post.map Prod.fst := by simp [span,(stamp p r).1]

theorem masks (r : HeaderReader) (p : List Height) (j : Height) (post : Tape) :
    (span r p j post).map Prod.snd=List.replicate p.length r++ .both::post.map Prod.snd := by
  simp [span,(stamp p r).2]

theorem heardOn (b : Bool) (r : HeaderReader) (on : r.reads b=true) (p : List Height) (j : Height)
    (post : Tape) : heard b 0 (span r p j post)=(p++[j]).map val++heard b 0 post := by
  rw [span,hearing b p r on]
  simp [heard,HeaderReader.reads,List.append_assoc]

theorem heardOff (b : Bool) (r : HeaderReader) (off : r.reads b=false) (k : ℕ) (p : List Height)
    (j : Height) (post : Tape) :
    heard b k (span r p j post)=max (peak k p) (val j)::heard b 0 post := by
  rw [span,silent b k p r off];simp [heard,HeaderReader.reads]

theorem endPeak (k : ℕ) (p : List Height) (j : Height) : max (peak k p) (val j)=peak k (p++[j]) := by
  simp [peak,List.foldl_append]
end W19SharedLeafSpan
