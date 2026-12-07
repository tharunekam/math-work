# Polynomial-size mixtures and simultaneous prime-band predictions

Suppose the limiting totient-ratio CDF has a finite strictly positive derivative at an interior x. Use its ordinary Euler product and the actual prime-bit law Q conditional on R in x+hI, where I is a fixed bounded interval of positive length. Put Y=1/h, H=log Y, c=30/43. Fix finitely many separated bands with c<a_1<b_1<…<a_m<b_m<1. Let A_j be the complete selected-prime mask in band j, A_0 all other prime bits through Y, and O the number of occupied designated bands. Comparisons are arbitrary mixtures of laws independently factoring across A_0,A_1,…,A_m. Within each block a component law is unrestricted. TV has maximum 1.

For 1≤r≤m, every mixture P with at most K≤C H^r components satisfies, uniformly in P,

    TV(Q,P) ≥ Q(O≥r) − o(1).                                             (1)

The overlap with the restriction of Q to {O≥r} tends to zero. The earlier result for r=1 also attained the bound with the all-empty comparison. No matching upper bound for r≥2 is needed here.

In particular, for mixtures of fully independent individual-prime laws, let N have Poisson mean ν=log(43/30). For every positive integer r,

    liminf inf_{K≤C H^r} TV(Q,P) ≥ Pr(N≥r)>0.                             (2)

Thus convergence in TV to the actual conditional law requires log K / log H to tend to infinity. A lower bound on mixing entropy holds even with an unbounded countable component set. If TV(Q,P_h)→0, then for the mixing weights λ_h,

    liminf Entropy(λ_h)/log H ≥ ν.                                         (3)

All three conclusions require the hypothesized positive derivative. They are necessary conditions on the conditional law, not a contradiction to that derivative.

## Simultaneous concentration estimate

In each occupied band define T_j=floor(B log p_j), p_j its smallest selected prime, with an extra empty symbol otherwise. B≥1 is an integer held fixed until after h tends to zero. For any r chosen bands J and any nonempty vector t of r codes,

    Q(T_j=t_j for all j in J) ≤ (C_0/(B H))^r.                             (4)

Here h may be made sufficiently small depending on fixed B and bands, whereas C_0 can be taken independent of B. To prove (4), dominate the joint indicator by the product of the selected counts in its r short multiplicative intervals. Clear one marked bit per interval in the usual independent Euler law, multiply the prior odds 1/(p−1), and omit the requirement that all the cleared bits be absent. For the smallest of the designated bands fix the other r−1 primes. If P is the lower end of its short interval and S the sum of the other cleared logarithmic jumps, separation gives S=o(1/P), uniformly. The remaining integral in the first prime is the one-bin bound of source 5ff3dc034a6e5ad688d61e328cb0175fe9b10a01 translated by S. More explicitly, the prime sum at each background value uses an interval of length O(hP²), with summed odds O(hP/H). The background values occupy an interval at distance O(1/P) from y=−log x of length O(1/(BP)+h). Differentiability at y bounds its mass by (C/B+o(1))/P uniformly in the fixed other primes. The shift S changes the two endpoints by the same amount, so the small length and the derivative error scale are preserved. The product is O(h/(BH)) once h is small enough for fixed B. For each of the r−1 other intervals contained in [P',exp(1/B)P'], the ordinary sum of prior odds is O(1/(BH)) by the prime upper bound on that interval (log of its length is comparable with H for fixed B). Clipping at band boundaries can only reduce both bounds. Sum over those primes and divide by the actual hit probability, asymptotic to a strictly positive constant times h. This proves (4). This joint estimate requires the marked-prime deletion calculation; separate marginal concentration bounds would not establish it.

## A sequential product comparison

Order the blocks A_0,A_1,…,A_m. The earlier multi-band predictor for T_j depends only on A_0,…,A_{j−1}. On the occupied event it is a nonempty integer within one of T_j except on an event of Q probability o_B(1). For fixed J let D_t be the event that its r selected codes equal t and all r agree with their history predictors within one, with the predictors nonempty.

For a single comparison product, independently sample every other block, including A_0, in full. For j in J sample a uniform seed U_j independent of all other seeds and all codes. A deterministic map F_j(t,U_j) can reproduce the conditional within-block mask law at each specified code t (the blocks are finite at each h). Define the maps arbitrarily on codes of zero probability. With u_j(t) the code marginal and all other randomness integrated out, this gives

    P_component(D_t) = (product_{j in J} u_j(t_j)) α(t),     sum_t α(t)≤3^r.        (5)

Indeed fix all seeds and all unselected blocks. At the first selected block the predictor is already determined, permitting at most three integer codes. Given any previously permitted prefix, all earlier complete masks are then determined from their codes and fixed randomness. The next predictor again permits at most three codes. Hence at most 3^r entire code vectors pass, before taking expectations. This works even when a past mask contains much more information than its code.

Let M=(C_0/(BH))^r. For mixture weights λ_l apply min(M,z)≤sqrt(Mz), subadditivity of min(M,.) and Cauchy–Schwarz twice. By (4) and (5) the overlap on these good cells is bounded by

    sum_{l,t} sqrt(M λ_l α_l(t) product_j u_{lj}(t_j))
       ≤ 3^(r/2) sqrt(M) sum_l sqrt(λ_l)
       ≤ 3^(r/2) sqrt(M K).

For K≤C H^r this is O(B^(−r/2)). The exceptional mass under Q is o_B(1). Union over all fixed r-element J and let h→0 before B→∞ to get (1).

## Refinement, entropy and precision

An independent-bit mixture factors at every fixed partition. Choose finer disjoint bands in (c,1), omitting gaps and endpoint neighborhoods of arbitrarily small total intensity. First take h to zero at each finite partition, using the conditional Poisson process from source e342fdcc071b376ce7fb7de46fe0d52f93bb8415. On refinement the probability of losing a point to a gap or a second point in a single band tends to zero, since the missed intensity and the sum of squared cell intensities tend to zero. This yields the Poisson tail (2). For arbitrary fixed real exponents, increase to the next integer; the tail is positive for every fixed r.

For countably many components, sort the weights in decreasing order and let L denote a random component drawn with those weights. Apply (1) to the unnormalized mixture on its first floor(H^r) terms. Its contribution to the occupied sector still vanishes (the same calculation applies to subprobabilities). All other terms contribute at most their total weight. After refinement as above this gives

    liminf Pr(L>floor(H^r)) ≥ Pr(N≥r)−limsup TV(Q,P_h).

Since λ_l≤1/l, Entropy(λ_h)≥E log L. For each fixed k and H>1, log L/log H≥sum_{r=1}^k 1_{L>floor(H^r)}, by the integer threshold and the elementary tail-sum inequality. Sum these bounds and send k to infinity when TV→0. The sum of the Poisson tails is E N=ν, proving (3). More generally at limiting TV error at most ε the lower bound is the sum of the positive parts of Pr(N≥r)−ε.

## Finite audit

Run `node replay.cjs` for 48 exact finite product models with one to four sequential predictors, code-dependent conditional mask data and mixtures of one or three components. The replay checks the per-seed branching count, normalization and squared overlap inequality with integer arithmetic. Its scope is the abstract comparison (5); the prime and differentiation estimates above are mathematical arguments.
