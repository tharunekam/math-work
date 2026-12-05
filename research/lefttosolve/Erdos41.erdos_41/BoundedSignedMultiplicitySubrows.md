# Infinite subrows of the critical host with bounded ordinary and signed multiplicities

For every fixed integer g≥1 the critical integer row A of [PerturbedB3Extraction.md](PerturbedB3Extraction.md) can contain an infinite subrow B_g with the following properties. Put α=g/(3g+2).

* B_g(X)≍_g X^α at every sufficiently large X.
* At every integer label t there are at most g unordered ordinary triples of values of B_g summing to t. There are also at most g signed rows ({a,b},c) of B_g with a+b−c=t and c distinct from each positive site. Repetitions within the positive pair are allowed.
* B_g is Sidon and retains all four-site exclusions of A. For g≥2 the proportion of actual ordinary rows with sum ≤T that have a nonunique label is O_(g,ε)(T^(−2/(3g+2)+ε)) for every ε>0. The identical estimate holds for the uncancelled signed rows with |t|≤T, with their competitors taken over the entire infinite row. For g=1 both proportions vanish identically.

One realization of A works for all g; the B_g need not be nested. In particular a single true B₃ subrow of the near-unique A achieves B₁(X)≍X^(1/5) at every large X, removing the logarithmic loss in [the earlier extraction argument](NoDenseB3Extraction.md). For the ordinary B₃[g] exponent alone, Cilleruelo's greedy theorem already gives the bound a_n≤2g n^(3+2/g). Here the chosen ambient critical host, the simultaneous signed bound, and the actual unique-row estimates are additional requirements. [Cilleruelo, *A greedy algorithm for B_h[g] sequences*](https://arxiv.org/abs/1601.00928).

## Sampling

Take the polylogarithmic-jitter construction in [PerturbedB3Extraction.md](PerturbedB3Extraction.md). Before its alterations the independent Bernoulli host has site probabilities p_x≤C(1+x)^(−2/3)(log(e+x))^K and total weight Σ_(x≤Y)p_x≪Y^(1/3). The expected number of proper, three-distinct host rows at any specified ordinary or signed label is bounded by a common M, also proved there. Its altered row A is Sidon, obeys the four-site exclusion, and retains at least a fixed positive multiple of Y^(1/3) sites in each sufficiently late occupied shell of scale Y=4096^j.

Put k=g+1 and λ=1/3−α. Independently thin each site with probability u_x=d(1+x)^(−λ) for a small fixed d>0. On every late occupied shell the retained part of A has at least c₀ d Y^α sites almost surely by conditional Bernoulli concentration. The upper prefix count is O(d X^α) almost surely, by the same argument and dyadic or geometric summation. The full thinned candidate host has independent site weights w_x=p_xu_x satisfying

    w_x ≪ (1+x)^(α−1)(log(e+x))^K,        Σ_(x≤Y)w_x ≪ Y^α.         (1)

For each sign pattern mark the largest site in every collection of k distinct representatives of the same label in the thinned A. Such collections will be called proper and disjoint when all 3k argument sites are distinct. Otherwise they will be called exceptional. We bound their cumulative counts up to vertex height Y before applying any marks. Constants may depend on g and the original host.

## A rank bound for exceptional collections

A fixed signed fibre of a Sidon set uses each site positively in at most one of its rows. Indeed, fixing one positive site determines the nonzero ordered difference between its companion and the negative site; if that difference is zero no uncancelled row is possible. Each site also occurs negatively in at most one row by uniqueness of pair sums. These statements allow a positive site to be doubled within its one row. Distinct ordinary representatives in a Sidon set have disjoint supports by cancellation of a shared site.

For a possible collection of k rows let V be the set of its distinct variable sites. In ℝ^k attach to each variable a column containing its coefficients in the k sums. Let M denote the resulting column matrix after quotienting by the line ℝ·(1,…,1). The condition that all k rows have the same label is exactly Mx=0. Before quotienting every column either has one nonzero coefficient, or two coefficients of opposite signs at different rows. Each row meets at most three distinct columns. All coincidences among argument slots are included in this description. A signed row's negative variable is always different from its positives.

For each subset J⊂V, with r(J) its projected rank, one has the alternative

    r(J)=k−1,         or         |J|≤3r(J).                          (2)

Use a graph with row vertices 1,…,k and an extra ground vertex 0. A single-entry column joins its row to 0; a two-entry column joins its two rows. Multiple edges are permitted. In the component of 0 with m row vertices, tree columns are linearly independent of rank m; the component has at most 3m edges by the row degree bound. A component on m≥2 rows away from 0 has rank at least m−1, as is seen by stripping the leaves of a spanning tree. It has at most 3m/2≤3(m−1) edges. Isolated rows add nothing. Consequently |J|≤3 times the rank before quotienting.

Further, if the original span contains the all-ones vector, the original span must fill ℝ^k. Otherwise one of the ungrounded components has rank deficient by one, or an isolated row is missing. A nonzero left null vector on a connected deficient component has all entries of the same strict sign: each two-entry column imposes a positive proportionality between the endpoint entries. Choosing that sign positive and extending by zero gives a null functional nonzero on the all-ones vector, a contradiction. If the original rank fills ℝ^k its quotient rank is k−1; otherwise quotienting preserves its entire rank. This proves (2).

An exceptional pattern has at most 3k−1 variables. Because α=(k−1)/(3k−1)<1/3, (2) implies

    α|J|−r(J)≤0                    for every J⊂V.                    (3)

For a proper disjoint pattern the same inequality holds for every proper J⊊V, with α|V|−r(V)=α on the full set. All the variables in that case are private to individual rows, whose coefficients still give full rank k before quotienting.

## Dyadic counting and joint ranks

The following weighted count is convenient. Suppose a pattern on V has matrix M, independent candidate site weights satisfying (1), and α|J|−rank_M(J)≤H for every J⊂V, with H≥0. The expected number of its realizations with all distinct variables up to Y is O(Y^H (log(e+Y))^C), for a constant depending on the fixed matrix, K, and the host. Put each variable x_i into [2^(e_i),2^(e_i+1)). Select a column basis greedily in decreasing order of e_i. Once sites for every nonbasis column are assigned, the homogeneous equations determine the real values of all basis sites uniquely if there is a solution. Nonbasis choices have total weight O(2^(α e_i)); an allowed basis value has weight O(2^((α−1)e_i)(1+log Y)^K). Use independence on distinct actual values before dropping distinctness in the upper bound for nonbasis choices. The power of 2 in the product is

    Σ_(j≥1) [α |{i:e_i≥j}| − rank_M({i:e_i≥j})].

This is at most H log₂Y, since the greedy basis has a basis of each threshold's column span. Summing O((1+log Y)^|V|) shell assignments proves the estimate. Therefore every exceptional pattern realized after the Sidon alterations of A contributes only polylogarithmically in expectation, by dominating it by unrestricted realizations of that same matrix on the full independent host. There are finitely many slot-identification patterns. Markov on geometric endpoints shows that all exceptional costs are o(Y^α) almost surely.

We also need a two-pattern version for two proper disjoint-within-themselves collections whose supports V₁,V₂ meet. They may concern different labels, but within each collection all outputs are equal. For their combined equation matrix at any U⊂V₁∪V₂,

    rank_joint(U) ≥ rank₁(U∩V₁) + rank₂(U∩(V₂∖V₁)).

Projection to the first block of equations has the first stated rank; columns belonging exclusively to V₂ span the second stated rank inside its kernel. These two cardinalities cover U disjointly. Since V₁∩V₂ is nonempty, the second set is always a proper subset of V₂. By (3) and its full-set exception, α|U|−rank_joint(U)≤α. The dyadic weighted bound yields O(Y^α polylog Y) for every such pair pattern.

## Proper disjoint collections at the critical exponent

Let Z_Y count all k-member proper disjoint collections of one sign pattern with every vertex ≤Y, in the full independent thinned host. For a single three-site row R, write P_R=∏_(x∈R)p_x and Q_R=∏_(x∈R)u_x. Disjointness permits the occurrence probability ∏ P_R Q_R to factor. AM–GM bounds the product of the k secondary weights by their mean k-th power. At any one label the total original row weight ΣP_R≤M; dropping disjointness in the remaining weighted sum therefore bounds the expected total, up to harmless ordering constants, by

    E Z_Y ≤ C_k M^(k−1) Σ_(R⊂[1,Y]) P_R Q_R^k
          ≤ C'_k M^(k−1) (Σ_(x≤Y) p_x u_x^k)^3
          ≤ C''_k d^(3k) Y^α.                                      (4)

Here the last dyadic sum uses 1/3−kλ>0 and 3(1/3−kλ)=α. In particular there is no logarithmic loss in (4).

Collections on disjoint supports have independent indicators. In the variance expansion, all potentially nonzero covariance terms are bounded above by joint occurrence probabilities for pairs meeting in at least one site. Identical collections are included. The preceding joint-rank estimate yields Var Z_Y=O(Y^α polylog Y). Chebyshev on geometric endpoints gives Z_Y≤C''_k d^(3k)Y^α+o(Y^α) almost surely. This covers both signs. To charge an occupied shell of scale Y, use the endpoint 4Y for all collections with their largest vertex in that shell. Choose d so small that the constants times d^(3k) are less than half the retained shell constant c₀d. All marks together then remove less than the available mass, leaving B_g(X)≍X^α. Every forbidden k-member collection would have had its largest site marked. This proves both pointwise bounds for the entire infinite row. Countably many g and secondary coin fields can be treated on the same initial probability-one event by conditioning.

## Fraction of nonunique labels

For any fixed η>0 small enough, (1) bounds the expected number of proper signed or ordinary independent-host rows at each label t by O((1+|t|)^(3α−1+η)). To see this, take the largest site in a dyadic shell of scale D≥|t|/6, choose the other two sites with total weight O(D^(2α)), and bound the one determined larger site by O(D^(α−1+η)). Sum the decreasing geometric powers. The analogous pair bound for a fixed sum or difference u is O((1+|u|)^(2α−1+η)). It also follows by specifying the smaller site and determining the larger.

Thus the expected number of pairs of disjoint proper rows with a common label in the output range |t|≤T is O(T^(max(0,6α−1)+3η)). Two meeting proper signed rows remaining in A must meet in exactly one site with opposite roles, by the four-site exclusion. They have the form a+b−c=t, c+d−e=t on five distinct sites. The expected weight of such pairs at t is bounded by

    C Σ_c w_c (1+|t+c|)^(2α−1+η)(1+|t−c|)^(2α−1+η).

For |t|≥2 split into c<|t|/2, |t|/2≤c≤2|t|, and c>2|t|. The first and last ranges use the dyadic mass bound O(D^α), giving O((1+|t|)^(5α−2+2η)). In the middle range one factor costs O(|t|^(2α−1+η)); use w_c≪|t|^(α−1+η) and sum the other factor for O(|t|^(2α+η)). This yields O((1+|t|)^(5α−2+3η)) overall. Nonunique ordinary proper rows are already disjoint by Sidon. Rows having a repeated site contribute O(T^(2α)) on either output range: for signed 2a−c the lacunary support of A forces max(a,c)=O(1+|2a−c|), as shown in [NearUniqueCriticalIntegerFibres.md](NearUniqueCriticalIntegerFibres.md). Each such label has at most g total rows after the alterations.

Markov and Borel–Cantelli on dyadic T absorb any additional fixed positive exponent loss, after which monotonicity handles all endpoints. For g≥2 we have α≥1/4 and 2α≤6α−1. The total participating rows with nonunique labels are O_(g,ε)(T^(6α−1+ε)), while each denominator is ≫B_g(T/3)^3≫T^(3α). Their ratio is O(T^(−(1−3α)+ε)), as asserted.

The [native integer minor check](receipts/signed-fibre-incidence-k2-k3.json) independently tests all 25 two-row and 392 three-row signed role patterns and all 28,260 subsets of their variable columns. Its [source](signed_fibre_incidence_check.js) enumerates the possible distinct negative attachments to positive sites and allows either repeated or distinct positives within every row. The general rank proof above applies to every k.
