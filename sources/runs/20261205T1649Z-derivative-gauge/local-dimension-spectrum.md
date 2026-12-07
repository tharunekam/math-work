# Simultaneous one-sided local dimensions of the ordinary totient distribution

Let μ be the limiting law of φ(n)/n over positive integers, and let F be its continuous distribution function. Write d̲±(x) and d̄±(x) for the liminf and limsup of log μ(I±(x,h))/log h as h↓0, with I−=(x−h,x) and I+=(x,x+h). Write D̄± for the upper one-sided density μ(I±)/h. Endpoint conventions agree since μ has no atoms.

**Theorem.** For every nonempty open interval J in (0,1) and every s in [0,1], the following set has Hausdorff dimension exactly s and packing dimension one:
    
    {x∈J : d̲−(x)=d̲+(x)=s, d̄−(x)=d̄+(x)=1,
           D̄−F(x)=D̄+F(x)=+∞}.

For s=0 the construction gives a nonatomic probability carried by this set. For s=1 both one-sided local dimensions exist and equal one. Both high-density windows occur at the same sequence of radii. No conclusion about a finite strictly positive ordinary derivative follows. This is an analytic proof on the owned research branch. No Lean verdict is claimed.

## The finite-product law

Use the classical independent model R=∏_p(1−1/p)^{B_p}, Pr(B_p=1)=1/p. If selected primes through Z are exactly the divisors of a fixed squarefree m, the event has probability ∏_{p≤Z}(1−1/p)/φ(m) ≥ c/(m log Z). Conditional on this event the remaining loss in the product is at most ∑_{p>Z}B_p/p, of expectation ≤∑_{n>Z}n⁻²≪1/Z. Markov gives a further independent event of probability ≥1/2 on which the loss is O(1/Z), with an absolute implied constant.

## The nested sets

Choose a finite seed product r0 strictly in J. To obtain one, choose K so large that crossing a point strictly inside J by multiplying a factor 1−1/p for p>K stays inside J. The product over all p>K tends to zero. Starting above all seed primes, put P_j=exp(b_j), and choose exactly one prime p_j∈[P_j,2P_j] at each level. The independent uniform choices give a probability ν; the limit point is the seed times their infinite product. The first b_1 is sufficiently large to keep the whole construction inside J and bounded away from zero. Write S_j=Σ_{i≤j}b_i and M_j=∏_{i≤j}#([P_i,2P_i]∩primes). The prime number theorem gives log M_j=S_j−O(Σ_{i≤j}(1+log b_i)).

Ordinarily take b_{j+1}=2b_j+√b_j. At isolated indices j=2^k (k≥2), for 0<s<1 take the maximum of that choice and S_j/s. For s=0 take b_{j+1}=b_j² at these indices. For s=1 keep the ordinary rule everywhere. The following three consequences suffice:

* liminf S_j/b_{j+1}=s. For 0<s<1, ordinary choices have S_j/b_{j+1}≥s−o(1) eventually. Indeed a jump establishes S_j/b_{j+1}=s, and on ordinary steps the ratio (S_j/b_{j+1}+1)/(2+o(1)) increases towards 1. At isolated jumps preceded by long ordinary stretches S_j/b_j→2, hence S_j/s eventually dominates the ordinary choice. The cases s=0 and s=1 follow directly.
* limsup S_j/(2b_j)=1. Always Δ_j=2b_j−S_j≥0, since b_{j+1}≥2b_j and Δ_1=b_1. On ordinary steps Δ_{j+1}=Δ_j+√b_j. Over a long ordinary stretch the starting Δ divided by the terminal b decays geometrically and the square-root contributions sum to O(√b_terminal). Thus S_j/(2b_j)→1 along the ends of the long stretches.
* b_{j+1}−S_j ≥ √b_j for every j. Also log b_{j+1}=O_s(log b_j), including the quadratic jumps at s=0; Σ_{i≤j}(1+log b_i)=o(b_j) because the b_i at least double.

For any one path, let m_j be the squarefree product of the seed primes and the first j chosen primes, and r_j=φ(m_j)/m_j. Then m_j≤C 2^j exp S_j. The limiting x satisfies
(r_j−x)/r_j=(1+o(1))/p_{j+1}, uniformly in the path. A change in the first differing p_i alters the prefix by at least c/P_i², whereas all later losses are O(1/P_{i+1})=o(P_i⁻²). Distinct level-j subtrees are separated by ≥c/P_j², with adjusted constants for the finite initial levels. Every level-j subtree lies in a window of length O(P_{j+1}⁻¹).

## Heavy windows on both sides

Write P=P_{j+1}, Z=P². For the right side prescribe exactly m_j through Z and use the small-tail event. Its outcome is to the right of x at distance O(1/P), and its probability is ≥c/(m_j log P). For the left side add one prime q in [P/8,P/4], keeping every other unused prime through Z absent. Since 1/q≥4/P and (r_j−x)/r_j≤(1+o(1))/P, all these outcomes lie to the left at distance O(1/P). The events for different q are disjoint and their odds factors sum to Σ_q 1/(q−1) ≫1/log P by the prime number theorem. The same independent tail event applies. Thus at a common h=C/P either side has mass ≥c/(m_j(log P)²). Its density tends to infinity because b_{j+1}−S_j−O(j+log b_{j+1})→∞. The lower dimensions on both sides are at most s.

## Hausdorff and packing estimates

For P_{j+1}⁻¹≤h≤P_j⁻¹ at most a bounded number of level-(j−1) subtrees meet a ball B(x,h), by their separation and P_j/P_{j−1}²→∞. At level j at most C(1+hP_j²) subtrees meet it. The resulting bound is

    ν(B(x,h)) ≤ C min(M_{j−1}⁻¹,(1+hP_j²)/M_j).

For 0<d<s this is O_d(h^d). If hP_j²≤1, use log M_j≥(s−o(1))b_{j+1}. Otherwise use min(A,B)≤A^{1−d}B^d and #children≥cP_j/log P_j. The prefactor on h^d is O(P_j^d(log P_j)^d/M_{j−1}), bounded because log M_{j−1}≥(s−o(1))b_j. For s=0, ν still has no atoms. At h_j=c P_j⁻² (fixed small c), every ball has mass ≤C/M_j. Along the dense-level subsequence log M_j/(2b_j)→1. Every set of positive ν-outer measure therefore has upper box dimension one, as any cover by balls of radius h_j needs ≫M_j balls. The countable-cover definition of packing dimension gives packing dimension one for a ν-full set.

For any finite measure, {lower symmetric local dimension ≤u} has Hausdorff dimension ≤u. Indeed at each such point there are arbitrarily small balls of mass ≥r^(u+ε). A disjoint 5r covering bounds the Hausdorff (u+ε)-content, and ε↓0 gives the claim. Removing these sets for rational u<s leaves a ν-full set with lower symmetric dimension ≥s, by the preceding Frostman estimate. Since a half-window has at most the mass of the centered window, both lower one-sided dimensions there are ≥s. Conversely, on the full level set the symmetric lower dimension is ≤s by comparison to either half-window. This gives the matching Hausdorff upper bound.

The locus where upper symmetric dimension is <1 has ν-outer measure zero. For each rational t<1 consider the sets where μ(B(x,r))≥r^t for every r smaller than 1/n. A separated r-net has O(r⁻ᵗ) points by disjointness of the r/2 balls. This bounds upper box dimension by t for each n, contrary to the preceding ν estimate on any positive-outer-measure set. A countable union covers the locus. On the remaining ν-full set both upper one-sided dimensions are ≥1. The previously proved compact interval bound μ(I)≥c_J |I|/(log(1/|I|))⁶ for every short interval I in a fixed compact interior interval gives both upper dimensions ≤1. One may first shrink J around the seed. This proves the theorem.

## Sources and scope

The compact-interval estimate is proved in [every-window-lower-bound.md](every-window-lower-bound.md) and checked independently in [compact-interval-lower-review.md](compact-interval-lower-review.md). The classical Euler product and local concentration are discussed by G. Tenenbaum and V. Toulmonde, *Sur le comportement local de la répartition de l’indicatrice d’Euler*, Functiones et Approximatio 35 (2006), 321–338, DOI 10.7169/facm/1229442631. For related measure-level dimension and Fourier questions see V. S. Sehrawat, [arXiv:2603.11196](https://arxiv.org/abs/2603.11196). These references are background. Priority for the simultaneous exceptional-level assertion is unverified.
