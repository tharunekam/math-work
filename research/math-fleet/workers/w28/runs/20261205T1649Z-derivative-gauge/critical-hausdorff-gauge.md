# The Hausdorff gauge h log(1/h) for possible positive derivatives in Erdős 50

Let F be the limiting CDF of φ(n)/n. Let E consist of the interior points at which the ordinary derivative exists and is finite and strictly positive. Then E is a countable union of sets E_n with covering numbers satisfying

    N(E_n,h) ≪_n 1/[h log(1/h)]    as h↓0.

Consequently E has σ-finite Hausdorff measure for g(h)=h log(1/h), and zero Hausdorff measure for every gauge o(g(h)). Allowing the two endpoints does not change these conclusions. This improves the previous bound with an iterated-logarithm factor. It gives no bound below one on Hausdorff dimension and leaves the possible existence of an individual point in E open.

## The two properties of a positive derivative

Put r_d=φ(d)/d for squarefree d≥1. By the [moving-cylinder obstruction](../20261204T0657Z-erdos50/negative/moving-cylinder-obstruction.md) and the [finite-prime differentiation criterion](../20261204T0657Z-erdos50/negative/prime-cutoff-differentiation.md), E is covered by uniform classes E_n as follows. Every x∈E_n satisfies

    |r_d−x| ≥ 1/[n d log(2d)]                 (all squarefree d).

Write D_n⊂[0,1] for the closed set defined by these inequalities. For every sufficiently large prime Z, uniformly in x∈E_n, the finite random prefix R=r_m, m=∏_(p<Z) p^(B_p), satisfies

    P(|R−x|≤2/Z) ≥ 1/(nZ).

Here the B_p are independent Bernoulli bits of means 1/p. Increasing n absorbs both the constant and the threshold. The [previous covering argument](../20261204T0657Z-erdos50/negative/exceptional-set-gauge.md) gives these uniform classes explicitly.

Fix Z and W=√Z. If |r_m−x|≤2/Z for x∈D_n, then m≥W for large Z depending on n. In fact any partial product d<W, including the empty prefix 1, has separation at least 1/[nW log(2W)]>4/Z. Since r_d≥r_m≥x−2/Z, this implies r_d>x. If p is the next selected prime after that prefix, the difference obeys

    1/[2n d log(2d)] ≤ r_d−r_m ≤ ∑_(q≥p, q<Z) B_q/q.

The right-hand side is the elementary finite product bound. The left uses 2/Z≤1/[2n d log(2d)].

## Removing bins with many selected primes

For integer j≥1 put I_j=[2^j,2^(j+1)), and K_j=∑_(q∈I_j,q<Z) B_q. Call bin j bad when K_j>j+1. Its exponential moment is uniformly bounded, since E 2^(K_j)=∏(1+1/q)≤exp(∑1/q)≤e. This uses only the length of the bin and the lower bound 2^j on its entries. Thus P(j bad) and E[K_j·1_(j bad)] are O(2^(−j/2)). For p after the last bad bin, write J=floor(log₂ p). Then

    p ∑_(q≥p, q<Z) B_q/q ≤ 2 ∑_(i≥0) (J+i+1) 2^(−i) ≪ log(2p).

This conclusion also holds for all p on a path without bad bins. For each next selected p with previous product d<W in this part of the path it gives p/log(2p)≤C_n d log(2d). The map u↦u/log(2u) increases for u≥2. Evaluating it at a sufficiently large multiple, depending on n, of d log²(2d) gives

    p ≤ C′_n d log²(2d).

Fix a candidate for the last bad bin j. After conditioning on all bits up to its right endpoint (exclusive), let a be their squarefree product. Relax the requirement that later bins be good *after* deriving the necessary prefix condition. If a<√W, the later primes must reach a relative product W/a, with each selected p obeying p≤C′_n aD log²(2aD) when the prior relative product is D. The [uniform prefix estimate](dense-prefix-stopping.md), applied with t=max(2,a) and a fixed C depending only on n, bounds this probability by O_n(log(2a)/log W). This remains true for a≥√W by the trivial probability bound 1. If there is no bad bin, the earlier product is 1 and the bound is O_n(1/log W). A separate [proof from the published smooth-number estimate](uniform-dense-prefix.md) gives the same uniform dependence. The conditional majorization only uses the independent future bits and includes all true paths assigned to j.

Write a_j for the product through bin j. Unconditionally the total contribution from paths with bad bins is at most

    C_n / log W · ∑_(j≥1) E[1_(j bad) log(2a_j)].

The sum is bounded uniformly in Z. The logarithm of the product before bin j has expectation O(j²), by the elementary bin bound ∑1/q≤1. It is independent of badness in bin j. Within bin j the logarithmic contribution is at most (j+1)(log 2)K_j. The two exponential estimates above make the sum converge, including cases where Z cuts a bin short. Adding the no-bad-bin bound proves P(dist(R,D_n)≤2/Z)≪_n 1/log Z.

## Packing the centres

Take a maximal 5/Z-separated subset of E_n. The radius-2/Z intervals about those centres are disjoint and each contains prefix mass ≥1/(nZ). Their union is contained in the preceding event, so there are O_n(Z/log Z) centres. Radius-5/Z intervals cover E_n. For every sufficiently small h, choose a prime Z between 10/h and 21/h, using Bertrand's postulate. Enlarging the covering intervals to length h gives the claimed estimate. Taking covers at arbitrarily small mesh gives finite g-measure for each class and zero measure for smaller gauges. The argument supplies a quantitative size bound on possible positive-derivative points. It does not establish a solution of the registered prize problem.
