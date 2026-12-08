module
public import RamseyClassicalMomentCriterion
public import ErdosFirstMomentFinite

public section

namespace Erdos77FirstMoment

/-- A uniform finite specialization of Erdős's classical first-moment lower
bound, obtained with an integer cubic estimate for the factorial ratio. -/
theorem scaled_first_moment_four (t k : ℕ) (scale : 2*t+4≤k) :
    k*2^t<SimpleGraph.diagonalRamsey k :=
  classical_first_moment _ k (by omega)
    (Erdos77RamseyEntropy.classical_moment_witness t k scale)

end Erdos77FirstMoment

#print axioms Erdos77FirstMoment.scaled_first_moment_four
