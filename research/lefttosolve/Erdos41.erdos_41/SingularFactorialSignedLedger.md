# Factorial control and a smaller global signed maximum on the singular host

There is one integer row with all the tangent, Sidon and four-site exclusions of [SingularGlobalSignedLedger.md](SingularGlobalSignedLedger.md), at least cR genuine six-site equal-sum supports in every sufficiently large shell R, and the strictly stronger global properties

    r(d) <= (2/3+o(1)) log |d| / log log |d|   as |d| tends to infinity,
    sup_(X>=1) (1/X) sum_(|d|<=X) r(d)! / L^(r(d)) < infinity

for a fixed L>1. The counts use all sites in the infinite row, including sites beyond the label cutoff. The same 2/3 maximum for both ordinary and signed labels already appears in [AlmostBoundedIntegerTripleFibres.md](AlmostBoundedIntegerTripleFibres.md), and [NearUniqueCriticalIntegerFibres.md](NearUniqueCriticalIntegerFibres.md) gives fixed-order averaged factorial tails. The simultaneous endpoint factorial-moment bound and preservation of a linear number of six-site conflicts per shell are the additional assertions proved here. The second statement in particular implies every global entropy estimate of the preceding paper with tau<1 in place of tau<1/3. We do not assert a universal bounded multiplicity.

Write B for the Sidon row before the alterations below, p_x for its independent raw probabilities and M_d for the raw disjoint-support matching number at a signed label d. The preceding paper proved a uniform lambda bound on the expected total proper raw representations at each d and P(M_d>=k)<=lambda^k/k!. It also proved a uniform power-saving on the probability that any raw representation of a label |d|<=X uses a site above X^1.1. Both apply here without changing the jitter or shell process.

## Overlapping signed records

In B, two different proper records of one d can share a site t only in opposite roles, since each site occurs at most once in each of its positive and negative roles. Furthermore any such intersecting pair must have exactly five distinct sites. Cross-adding its two signed equalities produces a nontrivial equal-triple comparison (or the proper records would coincide after cancellation). A comparison on four or fewer sites was already forbidden. The records therefore each have three distinct sites and intersect only at t.

Call an unordered such cross-role pair on five selected raw sites a gadget, without requiring further Sidon conditions. Its expected raw count h_d satisfies

    h_d <= K (1+|d|)^(−1/3+eta),   eta=1/100.

Indeed write its equations as x+y−t=d and t+u−v=d. Completing from the second record requires an unordered positive pair at d+t; completing from the first requires a directed pair difference at d−t. At least one of these targets has magnitude >=|d|. Sum the first known record using its bounded raw signed mean, then sum only the two fresh independent sites at the large target. Counting both orientations gives an upper bound with a fixed constant. For any target of magnitude z>=1 a two-site sum or difference has expected weighted count O((1+z)^(−1/3+eta)). For solutions with maximum <=4z one site is >=z/2, of probability O(z^(−2/3+eta)); the other sites have total weight O(z^(1/3)) and determine the first site up to a constant number of choices. For maxima >4z the signs require both sites >=2z and the global square-sum tail is O(z^(−1/3+eta)). Small targets have the uniform l² bound. These calculations use distinct new sites, so conditioning one triple creates no extra selector factors.

If three such gadgets at one d have disjoint supports, the expected number of these triple families is <=h_d³ up to an immaterial ordering constant, since their raw vertex selections are independent. In any realization containing such a true family, at most 30 true records can meet its 15 sites by the per-site incidence bound of two. Any additional record disjoint from this family costs an extra factor <=lambda in expectation when enumerating product configurations. Consequently

    E[ r_B(d) 1_{there exist 3 vertex-disjoint true gadgets at d} ]
      <= (30+lambda) h_d³.

Here one first bounds r_B(d) on the event by the sum over all realized raw disjoint gadget families of 30 plus the number of raw records disjoint from that family. Using raw gadgets on the right only enlarges it. These estimates do not assume the Sidon-survivor variables are independent.

## Two alterations

For every proper record of B with greatest constituent v, mark v for deletion if the signed ledger in B up to v already contains three vertex-disjoint gadgets at its label d. The count of sites marked at or below X is bounded by the sum of the preceding indicated quantities over |d|<=2X, because all constituents of the record attaining v are <=X. Thus its expectation is O(X^(3eta)+1). Almost surely the deletion count is o(X^(1/3)/(log X)^J) for each fixed J, by dyadic Markov. In the remaining row B' there cannot be three disjoint gadgets at a single d: the greatest constituent of their union would have triggered a deletion. For each d take a maximal family of disjoint true gadgets, now of size at most two. Their at most ten sites meet every other true gadget. Remove, just for this count, all records incident to those ten sites (at most twenty). The rest are pairwise disjoint; otherwise there would be a disjoint further gadget. Hence

    r_(B')(d)<=M_d+20     for all integers d.

Now define k_d as any fixed large positive bound at small shifts, and for sufficiently large s=|d| put

    k_d = 30+ceil((2/3+1/sqrt(log log s)) log s / log log s).

For each B' record mark its greatest vertex v if the B' prefix through v has more than k_d proper records at its label. In the final row the label has at most k_d records, since otherwise the latest site among k_d+1 such records would have been marked. The expected number of deletions through X is at most the sum, for s<=2X, of E[(M_d+20)1_{M_d+20>k_d}]. This is o(X^(1/3)/(log X)^J) with a summable dyadic relative error for every fixed J. More explicitly the factorial tail gives, for large s,

    E[(M_d+20)1_{M_d+20>k_d}] <= s^(−2/3) exp(−c log s / sqrt(log log s)).

Use k!>=(k/e)^k and log(k_d−20)=log log s−log log log s+O(1); the negative log-log-log correction is smaller than half the displayed slack for all sufficiently large s. Split the sum at sqrt(X) to keep this savings for the upper half of the logarithms. A dyadic Markov bound then gives the same negligible almost-sure deletion order, after using any larger fixed logarithmic power. This proves the maximum and preserves the all-rank cubic count estimates.

Both alteration counts are small enough to preserve the Omega(R) true six-site comparisons in each sufficiently large shell. Every site there belongs to O(R^(2/3) polylog R) possible raw six-site equal-triple comparisons, by the hereditary high-probability degree bound already proved. Thus o(R^(1/3)/(log R)^J) removals cost o(R) such supports for a sufficiently large fixed J. The normalized lost vertex mass is o(1) on all compact physical rescalings, including arbitrary phase tags. The previous continuum conclusions and small distinct-site exclusions apply to the surviving row.

## The endpoint factorial mean

Choose L>max(2,4lambda). Up to a constant depending on L the nondecreasing envelope of max(1,(m+20)!/L^(m+20)) bounds j!/L^j for all j<=m+20; successive ratios (j+1)/L show that the maximum occurs at an endpoint of the interval. Call this envelope F(m), including a fixed multiplicative factor if desired. P(M_d>=m)<=lambda^m/m! implies

    E[F(M_d)1_{M_d>=k}] <= C exp(−c k)

uniformly over d and integers k sufficiently large: sum the individual bounds (m+20)! lambda^m/(m! L^m), absorbing the polynomial in m into (2lambda/L)^m. The same bound for the constant-one term is immediate. In particular E F(M_d) is bounded uniformly.

For dyadic X put Y=X^1.1, k=floor(epsilon log X/log log X). Labels |d|<=X with M_d>=k contribute o(X) almost surely in the total weight, since the expected normalized tail is O(exp(−c k)), summable on the dyadic sequence even after halving the exponential rate. On the rest F(M_d)<=O(X^(2epsilon)). The event that any raw record at d uses a site above Y has probability O(X^(−b)) uniformly, as proved in the preceding article. Choose 2epsilon<b/2 to absorb the entire expected contribution of such labels into O(X^(1−b/2)). Dyadic Markov again allows actual removal from the estimate.

For the remaining finite statistic, truncate the raw matching through Y at k as above. On the hereditary event that the raw number through Y is O(Y^(1/3)), changing one site affects O(Y^(2/3)) signed labels and their matching numbers by at most one. The sum of F of the truncated numbers has coordinate Lipschitz bound O(Y^(2/3) X^(2epsilon)), and the same clipped-extension argument gives a Bernoulli variance proxy O(Y^(5/3) X^(4epsilon)). Shrink epsilon until the variance exponent is <2 and the coordinate exponent <1. Its expected value is O(X) and it is O(X) almost surely on all sufficiently large dyadic X by Bernstein–Freedman. Together with the discarded tails this proves the asserted uniform global factorial mean using r(d)<=M_d+20. Monotonicity extends the sum bound to every real X>=1.
