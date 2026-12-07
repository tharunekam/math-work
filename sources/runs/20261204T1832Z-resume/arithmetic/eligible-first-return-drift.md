# Total weight at first return to eligible positive-defect roots

Paper research note for the existing w28 Erdős 50 investigation at f0fcd83. The root-series criterion and previous low-cancellation prefix results use the same weights. This note estimates complete excursions of arbitrary length and reduces the weight still to be controlled to immediately consecutive eligible roots with a nearby prime. All estimates below are unconditional. They do not decide convergence of the remaining series.

Fix 0<a/b<1 in lowest terms. For a squarefree positive-defect pattern n set L=bφ(n), k=L−an>0, A=L/k>1, and W=1/[k log²(2A)]. Write p=P⁺(n), with P⁺(1)=1. A root is eligible if p<A. Follow the increasing-prime tree and retain only positive-defect descendants. Every ancestor of a positive-defect node also has positive defect, since the totient ratios strictly decrease along extensions. The initial n=1 is eligible. A first return from an eligible node means the next eligible strict descendant along a path, with no eligible intermediate vertex. A genuine excursion has at least one ineligible intermediate vertex.

**Theorem 1.** Uniformly over eligible n with A=A_n tending to infinity, the sum of W at all first returns reached by genuine excursions is

    O( W_n log log(3A) / log A ).

No cutoff on depth, on intermediate defects, on the primes in the excursion, or on small common divisors is imposed. Each individual eligible starting node, including bounded A, has finite total weight at its first returns.

**Theorem 2.** In the complete positive root tree, call an immediate eligible-to-eligible edge n→nq close if 0<q−A_n<A_n^(1/2). Then

    ∑_{eligible n} W_n < ∞   if and only if
    ∑_{close eligible-to-eligible n→nq} W_{nq} < ∞ .

At x=3/4, for the restricted sum on eligible n satisfying 3∤k_n, the same equivalence holds with exponent 1/10, restricting both sums to that hereditary subtree. This equivalence keeps the original weights on the landing nodes. It does not claim that the close edges have finite weight.

## Proof for arbitrary excursion length

The positive extension n→nq has q>A and

    k′=k(q−A),     A′=A(q−1)/(q−A),     W′/W=[log(2A)/log(2A′)]²/(q−A).

In particular A′>A. The extension is eligible exactly when q<A+√(A²−A). Thus an eligible extension has q<2A. At every ineligible extension with q≥5,

    q−A≥q/3,           A′/A≤3.                                      (1)

Indeed for A≥2 one has q≥A+A/√2>(3/2)A, and for A<2 the bounds follow from q≥5. The bounds also apply when the parent was already ineligible.

Let H(u)=log log(3u), and give an ineligible node with largest prime p the potential

    V(n)=W_n (A_n/p) H(p).

Two prime estimates used here are, uniformly for real P≥3 and primes p≥3,

    ∑_{q>P prime} H(q)/q² ≪ H(P)/(P log P),
    ∑_{p<q≤2p prime} 1/(q−p) ≪ H(p).                                (2)

For the first split into (2^j P,2^(j+1)P]. The prime upper bound π(z)≪z/log z and H(2^(j+1)P)/H(P)≪1+j give a convergent dyadic geometric sum. For the second, the short-interval Brun–Titchmarsh upper bound gives π(p+u)−π(p)≪u/log u for u≥2 uniformly in p. The offsets below 2 contribute O(1) as p is an integer. Partial summation from 2 to p gives O(1+∫₂^p du/(u log u)). We use the Montgomery–Vaughan interval form, also with fixed modulus 6 below.

At an ineligible parent, (1), exact W′/W and log(2A′)≥log(2A) give

    ∑_{ineligible children q} V(nq)/V(n)
      ≤ [9p/H(p)] ∑_{q>p prime} H(q)/q² ≪ 1/log p                   (3)

for p≥5. This controls the complete unbounded tail of one insertion: it is important to retain the A/p factor of the potential. The sum of W over unrestricted positive children need not be finite.

For the eligible children of an ineligible parent, necessarily p<q<2A≤2p. In particular there are none unless p<2A, and q−A≥q−p. Applying (2) now gives

    ∑_{eligible children} W(nq) ≤ W(n)∑_{p<q≤2p} 1/(q−p)
                                 ≪ W(n)H(p) ≪ V(n).                 (4)

The last comparison is required only when p<2A. Choose an absolute P₀≥5 so that (3) is at most 1/2 for p≥P₀. From any ineligible starting state of that size, the aggregate potential at the t-th wholly ineligible generation is at most 2^(−t) times the starting V. Summing (4) over those generations bounds the total W at all first subsequent eligible states by O(V). Nonnegative sums justify the iteration also for countably branching vertices.

At an eligible departure with large A, the first ineligible children obey (1) and have largest prime q>A. Hence

    ∑_{ineligible children} V(nq)/W(n)
      ≤ 9A ∑_{q>A prime} H(q)/q² ≪ H(A)/log A.                       (5)

All these children are past P₀ for A≥P₀. Combining (3)–(5) proves Theorem 1 at large A. For a fixed smaller starting node the initial tree with all primes below P₀ is finite. Each such state has only finitely many immediate eligible children, since q<2A. Its ineligible children with q≥P₀ have finite aggregate potential by (1) and the convergent prime tail in (2), with a constant depending on the starting state when A<3. This also proves finite total weight for the bounded-A departures. There are only finitely many eligible nodes with A≤B for each fixed B, because all their prime factors are <B.

## Immediate eligible children beyond a power-size offset

For these edges write u=q−A>0. Any eligible q has u<A. With

    f_A(u)=(1/u)[log(2A)/log(2A(A+u−1)/u)]²

one has W(nq)/W(n)=f_A(u) exactly. For large A and 0<u≤A, f_A is decreasing and 0≤−f_A′(u)≤f_A(u)/u. Indeed the positive logarithm in the denominator is T(u)=log(2A(A+u−1)/u), with −uT′(u)=(A−1)/(A+u−1)≤1. Consequently u f_A′(u)/f_A(u)=−1+2(A−1)/[(A+u−1)T(u)]∈[−1,0] once T(u)>2.

Fix 0<η<1, and either all primes (d=1) or a fixed reduced residue class modulo d=6. For N_A(u) counting these primes in (A,A+u], the interval form of Brun–Titchmarsh gives

    N_A(u)≤(2/φ(d)+o(1)) u/log u              (A^η≤u≤A) .           (6)

Here η,d are fixed, the o(1) is uniform in u and A, and replacing real interval endpoints by integral ones does not affect it. Use partial summation on [A^η,A]. Its upper endpoint contributes O(1/log A), since f_A(A)≪1/A. The negative lower-end term may be dropped for an upper bound; any included lower-end atom contributes at most f_A(A^η)=O(A^(−η)). Using the derivative bound and setting t=log u/log A yields

    limsup_{A→∞} ∑_{A^η≤q−A≤A} f_A(q−A)
      ≤ [2/φ(d)] ∫_η^1 dt/[t(2−t)²].                                (7)

This is for primes in the stated class. Uniformly in η≤t≤1, T(A^t)=(2−t)log A+O(1), which justifies the limiting integrand after (6).

For d=1, η=1/2, the bound equals 1/3+(log 3)/2<1. For d=6, η=1/10, it equals 9/38+(log 19)/4<1. For example one can evaluate using the antiderivative (1/2)log(t/(2−t))+1/(2−t) for 2/[t(2−t)²]. The strict inequalities follow from log 3<4/3 and log 19<3. At 3/4 and unit-modulo-3 positive terminal defect, all selected primes are 5 (mod 6): a selected prime dividing 6 would give ratio at most 2/3, and another selected prime 1 (mod 3) would give φ(n)≡k_n≡0 (mod 3). Conversely every positive ancestor of such a terminal node has only 5 (mod 6) primes and has defect 1 (mod 3). Thus the restricted case really is a subtree from 1; genuine excursions in it can be bounded by the unrestricted excursion sum.

## Summing on the tree of eligible vertices

Compress each positive path by retaining only its eligible vertices. Every vertex other than the initial 1 has a unique preceding eligible ancestor. Call an edge ordinary if it is a genuine excursion or an immediate eligible-to-eligible edge with q−A≥A^η, and close otherwise. By Theorem 1 and (7), for some fixed ρ<1, the sum of landing weights on ordinary outgoing edges from any sufficiently large A is at most ρW of its parent. Small-A eligible vertices are finite in number, and by Theorem 1 their first-return sums are finite.

For a finite depth truncation of the compressed tree let T_D be the total W through depth D. The root, ordinary children of all the bounded-A exceptions, and all close-edge landing weights have a fixed combined upper bound C if the asserted close-edge subseries converges. Then T_D≤C+ρT_(D−1). This inequality also proves each T_D is finite inductively. Monotone convergence gives total W≤C/(1−ρ). The reverse implication follows by inclusion and uniqueness of parents. This proves Theorem 2, with no restriction on the defect history leading to a close edge.

**Scope left open.** For example a return to raw defect 1 from an eligible parent of raw defect j has q−A=1/j, so this remaining range retains the original arithmetic issue. The weight of each such landing relative to its parent contains a factor j. The potential proof neither bounds their collective landing weight nor rules out a finite positive derivative at any rational or irrational point. Its general convergence equivalence and its hereditary restriction are distinct statements; convergence of just the restricted subseries would not imply convergence of the full series.

Primary analytic source: H. L. Montgomery and R. C. Vaughan, The large sieve, Mathematika 20 (1973), 119–134, interval Brun–Titchmarsh inequality, https://doi.org/10.1112/S0025579300004708 . The interval inequality may also be read as formula (1) in K. Ford, An explicit sieve bound and small values of σ(φ(m)), https://www.ford126.web.illinois.edu/wwwpapers/sigphi.pdf .
