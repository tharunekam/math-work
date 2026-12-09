import RankFiveEquationCircuit

noncomputable section
open scoped BigOperators
namespace WastlundRankFiveBoxRecurrence

open WastlundRankFiveBoxArithmetic WastlundRankFiveBoxData

def horizon (n : ℂ) : ℂ := (n-4)*(n-3)*(n-2)*(n-1)*n

/-- This is the numerator of the original 20 equations with each prior
pivot product multiplied in before adding two predecessors. -/
def forwardNumerator (m n z : ℂ) : ℂ :=
  WastlundRankFiveCircuit.node_n55 m n z

end WastlundRankFiveBoxRecurrence
