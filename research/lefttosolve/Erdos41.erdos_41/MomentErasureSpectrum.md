# The order of the complete erasure spectrum above logarithmic budgets

Let D(q,t) be the least size of a subset of the cubic moment curve that still defines the entire curve as its unique maximal B₃ completion after every deletion of at most t sites. There are positive absolute constants c,C such that for log q≤t≤c q and every sufficiently large q in characteristic greater than three,

    D(q,t) ≍ t + (q³t)^{1/5}.

Thus the transition occurs at t≈q^{3/4}. The exponent for intermediate budgets t≈q^β is (3+β)/5 when 0<β≤3/4 and β when 3/4≤β<1. The construction gives t+1 disjoint five-site witnesses per outsider simultaneously. For 0≤t<log q it also gives an upper bound C q^{3/5}(log q)^{1/5}. See the [ordinary and fixed-proportion results](SparseMomentDefiningSets.md) and the [sharp random threshold for fixed t](ResilientMomentThreshold.md).

The lower bounds follow from n>t and (q³−q)(t+1)≤C(n+1)^5 by the collision-record count. For the upper bound, retain the q parameter sites independently with probability p, and write n=qp for the expected seed size. Fix an outsider w and let M be the maximum number of pairwise disjoint retained edges of its five-site witness hypergraph. We prove

    E[M] ≳ min(q²p⁵, qp),
    P(M < c₁ min(q²p⁵,qp)) ≤ 2 exp(−c₂ min(q²p⁵,qp))

whenever the displayed minimum is larger than a suitable absolute constant.

## Mean and variance

Let X be the number of retained edges and Y the number of ordered intersecting pairs of distinct retained edges. An independent set of the intersection graph is a hypergraph matching. The elementary Turán bound gives M≥X²/(X+Y) with zero interpreted as zero when X=0. For instance, ordering vertices of the graph randomly and retaining each that precedes its entire neighborhood gives expected size Σ 1/(degree+1), which is at least this bound. Cauchy–Schwarz on expectations yields

    E[M] ≥ E[X]² / E[X+Y].

The [uniform degree and codegree estimates](MomentCurveUniqueCompletion.md) give E[X]≍q²p⁵ and E[Y]≪q³p⁹+q²p⁶. This proves the mean bound with absolute constants.

For site i let M_i denote the maximum matching when that site is forced absent. Then 0≤M−M_i≤1, and for each realization the sites with M_i<M belong to the union of any maximum matching. Hence Σ_i (M−M_i)²≤5M. Conditional variance in each Bernoulli coordinate is bounded by the conditional squared difference from M_i. Tensorization of variance (the Efron–Stein inequality) gives Var(M)≤5 E[M]. In particular, for large enough E[M], with b=⌊E[M]/2⌋ one has P(M≥b)≥1/2 by Chebyshev.

## An exponential lower tail

Let A be the samples with M≤b/2. Any sample with M≥b provides b disjoint edges on 5b sites. To reach A, at least b/2 sites within that union must change. In Talagrand's convex distance definition, give those 5b coordinates the common weight 1/√(5b) and all other sites weight zero. Its distance from A is at least √(b/20). Therefore P(A)P(M≥b)≤exp(−b/80). This yields the asserted lower tail uniformly. [Talagrand's product-space convex distance inequality, MIT lecture notes](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec18-23.pdf#page=29)

## Choice of seed size

Set L=max(t+1,log q), and take

    n = C [L + (q³L)^{1/5}],      p=n/q,

with C sufficiently large and c in the hypothesis sufficiently small to ensure p≤1. Then min(q²p⁵,qp)=min(n⁵/q³,n)≥C L. Choose C large enough that the lower tail is smaller than q^{-4} and its matching cutoff exceeds t. A union bound over fewer than q³ outsiders gives a single realization with more than t disjoint proper witnesses for every outsider. The size of that sample is at most 2n with probability tending to one. Every deletion of at most t sites therefore preserves the defining property.
