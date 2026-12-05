import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import PhysicalStates145x147

/-! Canonical Erdős 107 proof component ActualGate. -/
namespace W40Joint
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Coloring W40Reflection W40PairData W40FullPairs
def closed := (conflicts W40WaveTape.b147.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask
def Passed := closed = true
theorem geometric {i : Nat} (low : i<1899) (verified : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h :=
  W40WaveTape.result low W40WaveTape.b147 verified hp hq
end W40Joint
namespace W40FullPairs
abbrev Passed := W40Joint.Passed
abbrev pair_target := @W40Joint.geometric
end W40FullPairs

#print axioms W40Joint.geometric
