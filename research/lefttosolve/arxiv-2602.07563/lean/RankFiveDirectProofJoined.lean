import RankFiveDirectLattice
import RankFiveDirectDegreeCircuit
import RankFiveDirectGridJoined

namespace WastlundRankFiveDirect

/-- All integer samples and all three degree bounds compiled on the same
scalar circuit imply the equality for every complex input triple. -/
theorem real_identity (m n z : ℂ) : difference m n z = 0 :=
  WastlundRankFiveLattice.interpolate grid_zero
    (fun n z => WastlundRankFiveNodeGrades.degree_m 0 n z)
    (fun m z => WastlundRankFiveNodeGrades.degree_n m 0 z)
    (fun m n => WastlundRankFiveNodeGrades.degree_z m n 0) m n z

end WastlundRankFiveDirect
