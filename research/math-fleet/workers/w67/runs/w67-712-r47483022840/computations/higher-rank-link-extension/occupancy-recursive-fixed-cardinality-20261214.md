# Fixed-cardinality correlated precoverage (all ranks)

Root IN_PROGRESS. Lower construction only; no claim of unrestricted optimality.

Use the previous recursive mixed-occupancy clock construction, with deterministic missing set containing every (r-1,1) profile, and positive independent exponential clocks for remaining mixed children. Partition some eligible labelled children into disjoint groups G_j of size N_j. Independently in each group choose a uniform subset of exactly m_j children to mark missing, independently of clocks. Parents with a deterministic missing child can be ignored. All remaining parents with a marked child are already covered, and the rest delete their minimum-clock child. Recursion within monochromatic fibres is unchanged.

For child a let I(a) be its containing parents not deterministically covered; let C_i be the competitor set in parent i (excluding a). Distinct C_i are disjoint: two distinct parents a+e_i and a+e_j have componentwise minimum a and cannot share another child. For F subset I(a), let E_F be the sum of competitor rates across F; define L_j(F)=|G_j intersect ({a} union union_{i in F} C_i)|. Then exact survival is

J(a)=sum_{F subset I(a)} (-1)^|F| * lambda_a/(lambda_a+E_F) * product_j H(N_j,m_j,L_j(F)),
where H(N,m,L)=binom(N-L,m)/binom(N,m)=(N-m)_L/(N)_L, with value zero if L>N-m.

Indeed survival requires a not marked and none of the parent requests. Inclusion-exclusion conditional on clock of a gives each joint request event as the conjunction of no marks on a and its indicated competitors and all those clocks exceeding a. The group avoidance probability is hypergeometric; integrating lambda_a exp(-(lambda_a+E_F)t) gives the stated factor. This handles correlation without multiplying the marginal parent survival factors. The sets counted are disjoint except for the separately counted a, so L_j is additive. For arbitrary fixed weights multiply J(a) by the multinomial word probability and sum over eligible mixed a, then divide by 1-sum w_i^r (recursive completion); the capacity join extends to k>r. For whole-profile groups and uniform weights, compress by occupancy partitions as before; accumulate signed coefficients keyed by total E and L vector. The count of labelled occupancies of profile x is (q)_s/product_j m_j!, and its ordered-word mass is that count times r!/product_i x_i!.

## Exact dominance and strictness

Independent Bernoulli marks with common p within G condition on their total number K to give uniform K-subsets. K has binomial distribution; hence the earlier independent survival objective is the binomially weighted average of fixed-cardinality objectives. This remains true for independent groups simultaneously. At least one tuple of fixed cardinalities attains no smaller objective. If 0<p<1 and any cardinality has objective strictly below the independent value, some other cardinality is strictly above. In particular an independent interior optimizer beating both deterministic endpoints necessarily has a strictly better fixed-cardinality choice. This is a restricted optimization theorem, not an upper bound on the registered root.

## Replay

The accompanying JS replay evaluates every m for three pinned prior parameter tuples, with one group equal to the target profile. It recovers the prior independent directed upper endpoints exactly, then proves unique optimum over the integer cardinality at these fixed rates/fibre counts by comparing a candidate's lower bound with every other upper bound. All integer calculations are BigInt with signed term rounding at 10^65 and final directed bounds at 10^50. Rank 5 chooses all six distinct-label children (an endpoint, not a genuinely correlated gain); ranks 6 and 7 attain interior cardinalities. 7+29+721=757 cardinalities; 48+178+408=634 compressed signed terms across the three configurations. No comparison against the whole catalogue or global parameter optimum is claimed. No Lean proof of this new theorem yet.
