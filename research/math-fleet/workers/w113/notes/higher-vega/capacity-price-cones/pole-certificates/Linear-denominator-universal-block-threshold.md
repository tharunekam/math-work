# The optimal order of the universal dense-block threshold

For arbitrary site capacities n_i/D and an integral quota k/D, the exact quotient law for independently varying biregular densities holds whenever

    min_e p_e ≥ 20D/(20D+1).

The host, the nonnegative edge costs, the number of occupied sites, and all structure of the fine blocks may vary. One can take the better of this bound and D²/(D²+1) from Quadratic-denominator-biregular-threshold.md. For every even D≥4 the complete D-site example there requires density at least (D−1)/D for a uniform assertion over all costs and hosts. Hence the permitted distance from complete density has optimal order 1/D as D grows. No claim about the best universal multiplicative constant is needed.

As in the earlier theorem, it suffices to round every D-unit fractional selector, with marginals a_i of integral total, to an exactly quota-preserving random binary selector X, simultaneously satisfying

    p E X_i X_j ≤ L_p(a_i,a_j) for all i≠j and p≥20D/(20D+1).

Write R(a,b)=min(a(1−b),b(1−a)). By the exact rectangle identity it suffices to achieve −Cov(X_i,X_j)≥R/(20D), except where the smallest possible pair product already suffices. The following grouping scheme provides this comparison.

## Random exclusive groups

Call a site low when a_i≤1/20 and high when 1−a_i≤1/20. Constant sites may be omitted from every random choice. Work first with the low sites and write z_i=a_i>0. Independently assign each i a uniform integer label from 1 to K_i=ceil(5D z_i). A bucket of total mass at most 1/2 is made into one exclusive group. Split an overloaded bucket into singleton groups, with this exception: in bucket 1 keep all the sites with K_i=1 in one group and take all other sites as singletons. The protected group has mass at most 1/5, since each of its sites has mass at most 1/(5D). Thus all output groups have total mass at most 1/2. Make groups for high sites independently by the same procedure using their omission probabilities z_i=1−a_i.

Two low sites of proportions a≤b satisfy:

* If b≤1/(5D), they are always in the same exclusive group.
* If b>1/(5D), they finish in the same group with probability at least 1/(20Db).

For the latter bound their bucket labels coincide with probability 1/K_j, since K_i≤K_j. As 5Db>1, K_j≤10Db. Conditional on any such fixed common label h, every other low site ℓ independently contributes expected mass either zero or z_ℓ/K_ℓ≤1/(5D). Hence the expected total contributed by the other sites is at most 1/5. The two specified sites contribute at most 1/10. Markov's inequality gives conditional probability at least 1/2 that the others contribute at most 2/5 and that the entire bucket is retained. Averaging over common labels proves the bound. High sites obey the complementary assertions.

## Rounding the groups

For each low group of total mass A use a synthetic selected indicator of marginal A, selecting one internal site with probabilities proportional to its mass when the indicator is one. For each high group of total omitted mass B use a synthetic selected indicator of marginal 1−B, omitting a single internal site in proportion to its omission probability when the indicator is zero. Middle sites have their original marginals. The new total is an integer after subtracting the fixed surpluses of the high groups. There are at most D compressed variables. Use the exact random-matching then quota-preserving rounding from Quadratic-denominator-biregular-threshold.md. It gives nonpositive covariances for all different compressed groups, and in fact

    −Cov(Y_u,Y_v) ≥ min(uv,(1−u)(1−v))/D.

Choose the internal labels independently given these indicators. The conditional expectation of any one expanded-site indicator, given its compressed-site indicator Y, is an increasing affine function of Y. Its slope is a/A on a low group or (1−a)/B on a high group. Conditional on the grouping alone each original marginal is precisely a_i. Covariances of different groups therefore remain nonpositive under the independent label choices; averaging over the random grouping creates no correction term.

For two low sites, joint occupation vanishes if they are grouped together. If they are not, their joint probability is at most ab. For b>1/(5D) the unconditional covariance improvement is thus at least ab/(20Db)=a/(20D)≥R/(20D). Below the cutoff their joint probability is always zero. Complementation proves the high–high case, with exclusive omissions giving the smallest possible product.

For a low site a and middle site u∈[1/20,19/20] the compressed lower bound becomes

    (a/A) min(Au,(1−A)(1−u))/D ≥ a(1−u)/(19D).

Indeed u/(1−u)≥1/19 and (1−A)/A≥1. This dominates R/(20D) uniformly over the group partition. The complementary assertion applies to high–middle pairs. Between a low site a and high site of omitted mass d the gain is at least ad/D, since the corresponding synthetic A,B are at most 1/2 and min(A(1−B),(1−A)B)≥AB. Between two middle sites the elementary ratio min(uv,(1−u)(1−v))/R is at least 1/19. This proves the simultaneous rounding law for all pairs.

The integral unit rounding, the quotient endpoint upper bound, and the marginal-defect extension now follow exactly as in the preceding theorem. For the lower obstruction, at common p with even D the uniform fraction-half selector in the complete D-site host has unnormalized lower-rectangle energy D(D−1)(2p−1)/8, attained on an actual graphon, while the quotient costs pD(D−2)/8. These cross at p=(D−1)/D.

The companion rational checker computes actual pairwise group co-assignment probabilities using the complete finite weighted sum of other-site assignments, including inputs with a positive chance of overloading bucket 1. It also checks the compressed covariance inequalities, the complete-host bound and all scalar constants. The earlier checker independently executes the underlying exact finite dependent-rounding distribution.
