import StageSample
namespace W40StageBinding
open W40PackedBoard W40SharedWorlds W40Joint W40Coloring W40Reflection W40PairData W40FullPairs
def closed := (conflicts W40WaveTape.b2.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask
def Passed := Audited ∧ closed = true
theorem geometric {i : Nat} (low : i<1899) (verified : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h :=
  W40WaveTape.result low verified.1 W40WaveTape.b2 verified.2 hp hq
end W40StageBinding
#print axioms W40StageBinding.geometric
