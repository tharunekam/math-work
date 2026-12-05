import RetimedSharedStages
import WaveOuter
namespace W40RetimedOuter
open W40PackedBoard W40Joint W40FullPairs W40Coloring W40Reflection W40PairData
set_option maxRecDepth 131072
def closed := (conflicts W40WaveTape.b260.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask
theorem sufficient (ok : closed = true) : W40BoundPairs.Passed := by
  intro i low h hp hq
  exact W40WaveTape.result low W40WaveTape.b260 ok hp hq
theorem cover (ok : closed = true) (h : Coloring) : Target h :=
  W40BoundCover.cover (sufficient ok) h
end W40RetimedOuter
#print axioms W40RetimedOuter.cover
