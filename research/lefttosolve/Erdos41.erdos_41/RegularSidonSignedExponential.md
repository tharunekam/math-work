# Exponential and superexponential signed-ledger control

For every C>0 the Sidon row in [ArbitraryRegularSidonLambdaSix.md](ArbitraryRegularSidonLambdaSix.md) can be chosen to satisfy for some tau>0

    sup_(X>=1) (1/X) sum_(−X<=d<=2X) exp(tau r_X(d)) < infinity,

where r_X(d) counts proper unordered x+y−z=d with all three sites in A intersect [1,X], positive repetitions allowed, z distinct from both positives. This is simultaneous with regular count A(X)~C X^(1/3), global Λ(6), genuinely unbounded logarithmic signed fibers in moving bands, and zero upper logarithmic relative density for all ordinary B3 subrows.

Conversely, for every increasing sequence with A(X)~C X^(1/3), regardless of Sidon, the displayed exponential averages tend to infinity if

    tau >= 54 / ( C³ Beta(1/3,1/3) ).

In particular all convex increasing superexponentials have divergent means. The model supplies the upper bound for some small positive tau depending on C; the exact best constant is not determined here.

## Upper bound in the genuine integer model

Use the raw independent selectors of rate min(1,c x^(−2/3)) before any alterations. Denote by M_d the maximum number of pairwise site-disjoint proper signed raw records at label d through X. Put lambda_d equal to the expected number of individual such records. The earlier convolution proof gives lambda_d<=K_c(1+log(2+X/(1+|d|))). For any s>0,

    E exp(s M_d) <= exp((exp(s)−1)lambda_d).

Indeed the k-subsets of one maximizing matching are included among all k-element matching families. By independence within such families their expected count is at most lambda_d^k/k!. Expand (1+(exp(s)−1))^(M_d). Choosing s sufficiently small to have K_c(exp(s)−1)<1/2 and summing over all |d|<=2X gives expectation O_c(X).

Here is the almost-sure simultaneous estimate, which needs concentration instead of merely applying Markov at constant relative error. With probability 1−O_B(X^(−B)), the raw prefix has at most O_c(X^(1/3)) sites and max_d M_d<=K_(B,c)log(2X); this follows from the raw count Bernstein bound and the disjoint-family factorial bound of [RandomGlobalSignedFibers.md](RandomGlobalSignedFibers.md). Both conditions are hereditary. Fix B=8, use its degree constant, and choose s even smaller so that exp(s max M_d)<=O(X^(1/24)) on the good event. When a single raw site is removed, only O_c(X^(2/3)) signed labels are affected (choose the other two sites and orientations); their M_d each drops by at most one. Thus the sum Z=sum_d exp(s M_d) is Lipschitz there with coordinate bound O(X^(2/3+1/24)). For two good configurations interpolate through their intersection. Extend this real function with the same bound to the whole Hamming product, clipping to its good range O(X^(1+1/24)). Its expected value remains O(X): on the good event it equals Z with the proved expectation bound, and on the exceptional event use clipping. The exposure martingale again has conditional variance sum <=O(X^(1/3)) times the squared Lipschitz bound, giving O(X^(5/3+1/12)). At deviation X, Bernstein–Freedman has failure <=2exp(−c X^(1/4)) after adjusting constants. Consequently Z<=O(X) simultaneously for all sufficiently large integer X almost surely.

For fixed d the proper signed records in the final Sidon row meeting no plant have degree at most two per site, hence cardinal <=4 M_d. The O(log log X) plants supply at most O(log log X) additional records per label. Those records occur on only O(X^(2/3) log log X) labels, by counting all pairs of other sites and the choice of plant; the total number of sites is O(X^(1/3)). Choose tau<=s/4 sufficiently small. Outside those exceptional labels the sum is bounded by Z; on them the uniform good event gives exp(tau r_X(d))<=O(X^(1/12)), counting even the plant factor. Their aggregate is o(X). This proves the assertion after the deterministic and final random thinnings, all of which only reduce nonplant families.

## Universal lower bound, including at the critical coefficient

Let nu have density (C/3)x^(−2/3) on (0,1). Weak convergence of X^(−1/3) times the counting measure of site locations scaled by X to nu follows from cubic regularity. The signed histogram measures X^(−1)sum r_X(d) delta_(d/X) converge weakly to density rho of nu*nu*reflected(nu)/2. Inputs with any repeated site are O(A(X)^2)/X=o(1); this accounts for the unordered factor and the removal of cancellations. For a finite partition into intervals use Jensen for each interval and take limits of its record density and number of integer labels. Refining the partition and applying Fatou gives

    liminf (1/X) sum_d Phi(r_X(d)) >= int_(-1)^2 Phi(rho(t)) dt

for every continuous nonnegative convex Phi. Bounded truncation of the partition domain away from singularities also suffices.

Put alpha=C³ Beta(1/3,1/3)/54. For 0<t<1/4 the part with 2t<=z<=1/2 in the density formula is exactly

    alpha int_(2t)^(1/2) z^(−2/3)(z+t)^(−1/3) dz.

This follows from the beta convolution for x+y=z+t<1, where the endpoint-one restrictions are automatic. The integral is log(1/t)+O(1), because its difference from the integral of 1/z is bounded by a constant times t int_(2t)^(1/2) z^(−2) dz. In particular rho(t)>=alpha log(1/t)−O_C(1). If tau alpha>=1 the positive-side integral of exp(tau rho(t)) diverges. The same proof applies to any increasing superexponential convex Phi. This uses entire finite row prefixes and is independent of the stronger global fiber bound of the constructed example.
