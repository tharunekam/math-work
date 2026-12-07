# An exact second branch for the typical optimally completed height

Write c=e^(−γ), a=1/(1+2c), and a₀=(1+c)/(1+3c+4c²). Choose all residue classes through u=⌊αx⌋ uniformly by CRT; then optimize every remaining prime row through x for the fixed interval starting at one. For a₀<α<a the optimized height F satisfies

    F/x → [1+c−(1+3c)α]/c²   in probability.

Here a₀≈0.396 and a≈0.471. The branch α≥a instead has coefficient (1−α)/c as proved in TypicalHeight.md. This document proves neither a formula for α≤a₀ nor any exact extremal growth for max F=Y(x). All limits below are mathematical deductions using established analytic and hypergraph theorems; the associated finite Lean criterion and the numerical data have separate verification statuses.

## Maximum number of doubly useful prime rows

Let H=⌊Cx⌋ with 2α<C<4α, D=C−2α. Every fresh prime q can hit at most two old survivors because the latter have common parity. When it hits two their difference is exactly 2q; any other possible positive even multiple is at least 4q>H. The two sites have normalized left and right offsets l=n/x and h=(H−n−2q)/x, so l+h=H/x−2q/x. They lie in disjoint boundary regions of width Dx+O(1), because D<C/2. Represent such a choice by a three-element edge whose vertices are the tagged prime, the left site and the right site. Let M be the largest number of disjoint edges, forbidding repeated primes and repeated sites. For every individual phase,

    [1,H] is coverable exactly when X_H≤r+M,

where X_H is its old stock and r is the number of fresh primes. In one direction assign each covered site to one prime that covers it. The primes receiving two sites form a disjoint matching, and all other primes receive at most one. Conversely use a maximum matching and give the still-uncovered sites distinct remaining primes. The latter construction needs at most r−M sites because X_H−2M≤r−M. No condition is imposed beyond H.

With this normalization, assuming α+cD/(1+c)<1, we claim

    M/(x/log x) → m = cD/(1+c)    in probability.

For the upper bound, old sites in either boundary arm have limiting mass c times Lebesgue measure in units x/log x. This follows from the full-CRT variance bound at each interval endpoint, then a finite grid and monotonicity; any fixed error tolerance can be taken arbitrarily small at the end. For a matching of normalized mass b it follows that the least possible sum of the left offsets is b²/(2c), up to o(1), in the same mass normalization. For example integrate the inequality “the number selected with offset exceeding t is at least the total selected minus the number available up to t.” The same holds on the right. In the prime coordinate t=q/x, density is one by PNT and t≥α. The least possible selected sum of t is αb+b²/2. Summing l+h=H/x−2t therefore gives b²/c≤bD−b²+o(1), proving the upper bound uniformly over matchings. These integral comparisons also hold along any subsequence of masses, so no advance convergence assumption is used.

## A fractional construction with the exact three marginal densities

Put s=m/c=D/(1+c), so D=s+m. Let Z be uniform on the two-dimensional sphere in three-dimensional space. Choose three vectors U,V,W of lengths s/2,s/2,m with U+V+W=0, which is possible because m=cs<s. Every fixed projection on a unit vector is uniform on [−1,1]. Hence

    l=s/2+U·Z,  h=s/2+V·Z,  t=(C−l−h)/2

are individually uniform on [0,s], [0,s], [α,α+m], respectively. Give this coupling total mass m. Its normalized marginal densities are c, c and 1. The construction is a particular instance of the classical joint mixability of uniform laws; the sphere formula gives it directly.

To get a bounded smooth density w(l,h), shrink l,h simultaneously towards (s/2,s/2) by a fixed factor 1−ε and multiply the total mass by this same factor. This preserves the three marginal caps and pulls all three supports strictly inside their allowed intervals. Convolve the two-coordinate measure with a sufficiently small nonnegative smooth probability kernel. Each one-dimensional marginal is convolved with its corresponding projected kernel, so none of the three marginal L∞ bounds increases. The geometric relation t=(C−l−h)/2 is preserved, and the support still lies in the interior. This gives mass arbitrarily close to m. First fix the smooth density; all limits in x occur before ε is sent to zero.

## The actual integer and prime degrees

Let L=log x, K=2C₂c², where C₂=∏_{p>2}(1−1/(p−1)²). The following local counts hold simultaneously on any fixed mesh of the compact support, with probability tending to one. A fixed q contributes (K+o(1))x/L² valid pairs per unit length of l, and a fixed surviving site in either arm contributes (K/c+o(1))x/L² valid incident edges per unit length of t. Here and below the mesh intervals have fixed positive lengths; an equivalent uniform formulation has additive o(x/L²) per queried interval. The o-terms and upper/lower testing probabilities can depend on the fixed mesh. There is no assertion of independence between different q or sites.

For q fixed, pre-sieve the potential left endpoints through v=L^8. For each odd p≤v the two forbidden residues differ because q>u, and they coincide for p=2. The uniform CRT Bonferroni argument from PairedGain.md gives the exact product density to relative error o(1) in each fixed interval. Explicitly truncate at consecutive orders k≈K₀loglog v for a sufficiently large absolute K₀, using Σν(p)/p≤2loglog v+O(1), and bound the accumulated rounding errors by (2v)^(k+2)=x^o(1). Random remaining old rows retain exactly the ratio of the two-site products in expectation. The full product is asymptotic to K/L² by Mertens. McDiarmid on p>v with influences ≤4⌈O(x)/p⌉ and tolerance x/(L²loglog x) has failure exp(−Ω(L⁴/(loglog x)²)). Thus all q and any fixed finite menu of intervals have the stated counts. Translating the interval with the fixed q or a fixed site is harmless: the pre-sieve remainders are origin-uniform.

For a fixed site n condition on its survival. At each prime p≤u the row is now uniform among the p−1 classes missing n, independently between primes. At p=2 every candidate n±2q has the correct parity. Conditional on any particular configuration through v, candidate primes q in the given q-range avoid exactly one **nonzero** residue modulo each odd p≤v in order that n±2q survive that small prime. Nonzero follows because n survives. The pre-sieve of the primes therefore has density ∏_{2<p≤v}(1−1/(p−1)) relative to prime count. To see the uniform asymptotic, use the same Bonferroni truncation: for each squarefree d in a summand there is exactly one prescribed class coprime to d, and its prime main term is interval-li/φ(d). Each d≤v^(k+1)=x^o(1) occurs once with absolute coefficient at most one. Bombieri–Vinogradov, with the maximum over reduced residue classes and over endpoints (or partial summation), bounds the sum of the absolute prime errors by O_A(x/L^A) for any fixed A, since the moduli lie below x^(1/3). This is negligible compared with x/(L log v). The remainder from the truncated main Euler product is again bounded by S^k/k!, here S=Σ1/(p−1). This establishes the conditional pre-sieve estimate for all allowed choices, including choices depending on n.

For p>v the conditional retention probability of the other endpoint of each q is 1−1/(p−1). The two endpoints are distinct modulo p because q>u, q is prime, and p is odd. Given the early rows, changing the p-class affects at most O(x/p+1) candidates in the q-coordinate, using the invertibility of 2. The same concentration argument and union over O(x) potential sites prove the degree result simultaneously for all surviving sites in both roles. The full retention product is ∼2C₂c/L, giving K/c as stated. In the union argument one bounds the probability “n survives and its degree is bad” by the conditional error; no independence between survival and degree is assumed.

## Rounding the fractional construction on the true prime hypergraph

On each actual three-vertex edge put fractional weight

    ω_e = 2 w(l,h) L²/(K x).

The q-weight sum is 2∫w(l,C−2t−l)dl+o(1), at most 1+o(1); the factor two is the Jacobian of t=(C−l−h)/2. At any surviving left site the sum is (2/c)∫w(l,C−l−2t)dt+o(1)=(1/c)∫w(l,h)dh+o(1), also at most 1+o(1). Symmetry gives the other arm. Total weight is (∫w+o(1))x/L by summing over prime q and applying the PNT again. To justify weights depending on both coordinates, approximate the fixed smooth w uniformly on a rectangular mesh, using the local degree counts above and its bounded derivatives. Along a q-line or a site-line any weight can equivalently be approximated on its natural l- or t-mesh. The errors are uniform by compact support and the deterministic upper degree bounds. One can choose an arbitrary small fixed approximation error, take x large and then send that error to zero.

For completeness, retain each edge independently with probability Tω_e, where T=x^(1/5). These probabilities are less than one for large x. Degree concentration, union over the O(x) vertices, and concentration of the total number of edges give a thinning with maximum degree at most (1+o(1))T and at least (∫w−o(1))Tx/L retained edges. Every pair of vertices occurs together in at most one edge: the two sites determine q, and a site with q determines its partner. Kahn's bounded-rank list-edge-coloring theorem therefore gives a proper edge coloring in at most (1+o(1))T colors. This form does not require a minimum degree. If desired, take T along the fixed-error argument with an arbitrary small slack in all marginal bounds. The maximum degree tends to infinity since the average is bounded below by a fixed positive multiple of T (there are O(x/L) non-isolated relevant vertices on the concentration event). A largest color class gives a matching of cardinality at least (∫w−o(1))x/L. Letting the smoothing/shrinkage vanish proves the claimed lower limit m.

Finally X_H/(x/L) tends to cC, and r/(x/L) tends to 1−α. In the interval where m=c(C−2α)/(1+c) applies, coverability switches at cC=1−α+m, whose root is the displayed formula. Its slope difference is c²/(1+c)>0. For α strictly between a₀ and a the root is strictly between 2α and 4α, and α+m<1, so both neighboring test heights remain inside the proved domain. In this range the root is also below 2. Use fixed heights just above and below the root and monotonicity to obtain convergence in probability. No extension to the endpoints is asserted here.

## Reproducibility and references

The additive relation, both degrees, the Jacobian, and marginal smoothing have an independent mathematical review. The small-prime progression remainder and bounded-rank rounding are supplied explicitly above. The finite verifier independently searches for disjoint pairs with distinct prime labels; see its recorded exact counts and search cap. A finite sample does not establish a limiting coefficient.

[H. L. Montgomery and R. C. Vaughan, reduced-residue moments](https://doi.org/10.2307/1971274) · [Bombieri–Vinogradov, statement including averaged prime progression errors](https://personal.science.psu.edu/rcv4/Bombieri.pdf) · [Wang–Wang, joint mixability of uniform distributions, Theorem 3.1](https://sas.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf) · [Kahn, *Asymptotically good list-colorings*](https://doi.org/10.1006/jcta.1996.0001) · [Pippenger–Spencer's earlier nearly-regular edge-coloring theorem](https://doi.org/10.1016/0097-3165(89)90074-5).
