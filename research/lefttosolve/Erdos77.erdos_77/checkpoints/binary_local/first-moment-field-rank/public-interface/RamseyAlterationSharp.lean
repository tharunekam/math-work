module
public import RamseyAlterationCriterion
public import RamseyAlterationObstruction

public section

namespace Erdos77RamseyEntropy

/-- At k=4 the uniform 2t+2 target would require eight vertices. No
choice of the original sample size n enables the ordinary alteration
estimate to guarantee eight survivors in this case. -/
theorem no_uniform_two_offset (n : ℕ) (hn : 8≤n) :
    (n-8)*2^((4 : ℕ).choose 2)<2*(n.choose 4) := by
  simpa only [binomialViaFalling_eq] using alteration_cannot_certify_eight n hn

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.no_uniform_two_offset
