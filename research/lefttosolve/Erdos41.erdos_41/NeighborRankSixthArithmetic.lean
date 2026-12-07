module
prelude
public import Init.Omega
public import Init.Grind
public import Init.GrindInstances.Ring.Int

@[expose] public section
namespace Erdos41.NeighborRankSixthArithmetic

theorem paired_ranks (n : Nat) (large : 2^22≤n) :
    let m:=15*n/16
    2^21≤m ∧ 9*n≤10*m ∧ 15*(n-m)≤n ∧ 16*m≤15*n := by
  dsimp
  omega

/-- The four rational comparisons for the cutoff, the probability of an
endpoint switch, the triangle inequality and the mixed fourth-moment gap. -/
theorem margins :
    2^24/2^17 + 4*(2^24/2^21) + 30 < 2^24/2^16 ∧
    (225+2*128)*49 < 128*225 ∧
    (2*128+7)*3 < 7*128 ∧
    9*(2^21-8)>8*2^21 := by decide +kernel

end Erdos41.NeighborRankSixthArithmetic
#print axioms Erdos41.NeighborRankSixthArithmetic.paired_ranks
#print axioms Erdos41.NeighborRankSixthArithmetic.margins

