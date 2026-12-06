# A fixed raw-moment budget cannot close the proposed R2

Source audited: the 74-line `reductions/Erdos66.erdos_66.R2.lean` in [upstream PR 192812](https://github.com/lefttosolve2/open-math-agents/pull/192812). This note is about that proposal's H2. Its conditional H1 and the original Erdős conjecture are different assertions.

**Proposition.** Fix c>0, an integer k≥1, and a positive function e(n)=o(log n). For all sufficiently large integer m there is a horizon N such that, for every finite collection of arbitrary integer-valued functions Z_s(n), and all nonnegative weights w_s, the proposed strict H2 inequality fails. This includes representation counts, irrespective of any dependence in the indicators.

**Proof.** Write p=2k and I_m for the integers in the real interval [exp((m+1/4)/c), exp((m+3/4)/c)]. Its cardinality is at least exp(m/c)(exp(3/(4c))−exp(1/(4c)))−1. Every n in I_m has dist(c log n, Z)≥1/4. For large m all these n satisfy 0<e(n)≤log n≤(m+1)/c. Hence for every s and n in this interval,
`((Z_s(n)−c log n)/e(n))^(2k) ≥ (c/(4(m+1)))^(2k)`.
The sum of the right side over I_m tends to infinity because an exponential dominates each fixed polynomial. Choose m so this sum is at least 1. Choose N to be the floor of the upper endpoint. All remaining summands are nonnegative. Multiplying by w_s and summing proves the full normalized moment budget through N is at least the total weight. This contradicts the required strict inequality, including when all weights vanish. The lower bound is uniform over the weights and over the horizon-dependent choice of functions.

In raw moments, unavoidable integer-rounding noise accumulates over every coordinate. A first-moment bound on the number of actual threshold violations avoids charging this noise at coordinates that satisfy their tolerance. Such a bound still needs a mathematical construction. The estimate above supplies neither a disproof of Erdős 66 nor a proof about the feasibility of the canonical R1 rounding hypothesis.
