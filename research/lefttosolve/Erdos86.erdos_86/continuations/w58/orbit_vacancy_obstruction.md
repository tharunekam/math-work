# Quantitative obstruction to vacancy repair inside a square-parity orbit

Written mathematics, with a finite exact replay of the local count and small-dimensional orbit census. No unrestricted density bound or kernel certificate.

## Theorem

Let V=2^n, F=n(n-1)V/8, and let 0<q<=1/2. There are square-free graphs obtained by independently deleting edges with probability q from a covered half-density parity template, with the following property. For n tending to infinity and any q=q_n such that n q^2 tends to infinity, one can choose the graphs G so that

    p(G)=(1-q)/2+o(q),   N_0(G)=(1+o(1)) q^2 F,

and every vertex switch of G has at least (1/2-o(1)) q^2 F monochromatic squares (empty or full). Consequently every square-free representative of its square-parity orbit has at least that many empty squares. For fixed q the density tends to (1-q)/2 and the vacancy fraction in the entire feasible orbit is bounded below by q^2/2 in the limit. Taking q=n^(-1/4) produces near-half graphs with no covered representative in their entire orbit. These graphs are below half density, not unrestricted near-maximizers under the hypothesis of a positive limiting surplus.

## Proof

Use the parity template T with row i present exactly when the sum of the bits other than i is odd. Each row is half occupied; every square has exactly two adjacent present edges and exactly two adjacent absent edges. Independently keep each present edge with probability 1-q. The resulting G is square-free as a subgraph of T.

Fix any vertex gauge g:Q_n -> {0,1}. After switching G by g, the two originally absent edges of each square have deterministic bits given by the endpoint XOR of g. Call the square bad for g if these two bits agree. At the unique common endpoint x of the absent edges, agreement is exactly equality of the labels g on their other endpoints. If x has k_x absent incident template edges and a_x of their neighbors have gauge label one, its bad-square count is

    choose(a_x,2)+choose(k_x-a_x,2) >= k_x(k_x-2)/4.

Each square has exactly one such center. Since sum_x k_x=nV/2 and sum_x k_x^2>=n^2 V/4 by Cauchy-Schwarz, the number B_g of bad squares satisfies

    B_g >= V n(n-4)/16 = F (n-4)/(2(n-1)).

For a bad square the two random present-template bits must each equal one prescribed bit after undoing the gauge in order that all four switched bits agree. Independence of their deletion variables gives probability at least q^2, since either value has probability at least q. A nonbad square cannot be monochromatic. Each independent deletion variable enters at most n-1 of the square indicators.

Here is a self-contained read-k lower tail bound. Let Y_j be indicator functions of independent variables, each variable occurring in at most k functions. For nonnegative functions f_j of these variable sets,

    E product_j f_j <= product_j (E f_j^k)^(1/k).

Indeed integrate one variable at a time; apply Holder with exponent k to the at most k factors depending on that variable, completing the list with constant-one factors. Replace each of those factors with its L^k norm in that variable. The remaining variable sets only shrink. Successive L^k norms commute by Fubini, so induction over the independent variables gives the displayed bound. Apply this with f_j=exp(-t Y_j) and t>=0. If each E Y_j>=a, then

    E exp(-t sum_j Y_j) <= (1-a+a exp(-kt))^(m/k)
                          <= exp[-ma(1-exp(-kt))/k].

Markov with kt=-log(1-d), for 0<d<1, yields

    Pr(sum_j Y_j <= (1-d)ma) <= exp[-d^2 ma/(2k)].

The last inequality follows by integrating -log(1-d)>=d from zero to d. The same calculation with positive t gives the upper tail exp[-d^2 ma/(3k)] for d in (0,1) when all means equal a (use (1+d)log(1+d)-d>=d^2/3).

For fixed g take m=B_g, a=q^2, k=n-1. With union bound over at most 2^V gauges, the probability of any gauge with fewer than (1-d) q^2 V n(n-4)/16 monochromatic squares is at most

    exp[V log 2 - d^2 q^2 V n(n-4)/(32(n-1))].

Choose d tending to zero with d^2 n q^2 tending to infinity, possible by the hypothesis. This bound tends to zero. The original number of vacancies is a read-(n-1) sum of F indicators with means exactly q^2 (both template-present edges deleted), so the two tail bounds give N_0(G)=(1+o(1))q^2 F with probability tending to one. The edge count is a sum of nV/4 independent retention bits, so its deletion count is (1+o(1))q nV/4 by Chebyshev; thus all assertions hold simultaneously. Square parity is invariant under gauge, and every labeling with the same square parities is a vertex switch by the integration argument of full_switch_orbit.md. For a feasible square-free representative, full squares cannot contribute to the monochromatic count. This proves the claim.

The scale q>>1/sqrt(n) is needed for the union estimate above; the argument does not give a counterexample among graphs with positive surplus. It excludes a universal exact coverage theorem for switch orbits, and excludes an o(v)-vacancy repair for arbitrary near-half inputs by switching alone. A method targeting cofinal unrestricted extremizers could still exploit their extra density or saturation.

## Small cube census

For a fixed labeling and one parity class of vertex labels, each even square either is already nonmonochromatic because the two edge bits meeting an opposite-side corner differ, or imposes one XOR relation on the two opposite-side labels. Indeed with even square parity, if those two bits agree, the other pair of adjacent bits must differ to avoid a monochromatic square. Thus covered-orbit feasibility with one side fixed is exactly consistency of a signed graph of XOR constraints. A spanning-forest integration gives the labels if consistent. Enumerate all tree-normalized cochains (zero on a fixed spanning tree, one unique representative per gauge orbit). The replay enumerates all 2, 32, and 131072 such representatives in dimensions 2,3,4 respectively and obtains a covered representative for each; it checks each resulting graph by literal face counts, not just the constraint solver. This does not extrapolate to larger dimensions. The new probabilistic theorem shows it cannot extrapolate to all dimensions.

The finite replay additionally checks the missing-wedge count and bound for every gauge modulo constants through Q4 and deterministic sampled gauges through Q10, and tests all four random edge-bit possibilities on individual faces through Q5. It does not simulate the high-dimensional probability union bound or establish it by finite search; the proof above supplies that step.
