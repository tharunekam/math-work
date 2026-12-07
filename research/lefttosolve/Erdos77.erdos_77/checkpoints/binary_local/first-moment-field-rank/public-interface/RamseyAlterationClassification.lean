module
public import RamseyAlterationBoundary
public import RamseyAlterationCriterion

public section

namespace Erdos77RamseyEntropy

/-- Exact scope of the ordinary Erdős first-moment alteration condition
for guaranteeing k*2^t surviving vertices. The quantifier on n runs over
all choices of the initial population. -/
theorem alteration_criterion_iff (t k : ℕ) (hk : 0<k) :
    (∃ n : ℕ, k*2^t≤n ∧ 2*(n.choose k)≤(n-k*2^t)*2^(k.choose 2)) ↔ 2*t+3≤k := by
  constructor
  · rintro ⟨n,hn,certificate⟩
    by_contra short
    have fail := alteration_boundary_failure t k n hk (by omega) hn
    omega
  · intro scale
    refine ⟨(k+1)*2^t,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · simpa only [Nat.succ_mul,Nat.add_sub_cancel_left] using scaled_alteration_budget t k scale

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.alteration_criterion_iff
