# A neighborhood theorem for arbitrary weights on support 2039

Let the five groups A={0,6,9}, B={2}, C={4}, D={1,7,10}, E={5,8} have total weights q₀,…,q₄ in that order. The vertex weights inside each group are arbitrary. Let P=w₆+w₁₀, N=w₇+w₉, and M=w₈P+w₅N. Write m for minimum unordered edge energy of a half. On the region

    maxᵢ |qᵢ−1/5| ≤ 1/100,       max(P,N) < (152/651)q₄,

one has m≤1/50. Equality holds exactly when all qᵢ=1/5 and M=0. Consequently all fully supported weightings in this region are strict. The region contains a relative neighborhood of every point of the closed segment qᵢ=1/5, P=N=0, including the endpoints at which one twin has zero weight. The equality description also accounts for the other balanced five-cycle blowups meeting those endpoints.

## Ten feasible halves

Index the groups modulo five. Let sᵢ=qᵢ₋₁+qᵢ₊₁. For each i, fill its two neighbor groups completely; the residual rᵢ=1/2−sᵢ goes into either i−2 or i+2. Spend that residual proportionally to the pivot group's vertex weights. When max sᵢ≤1/2, the residual is nonnegative and fits in each pivot group, because the other two unused groups form another nonadjacent pair. At a zero pivot mass the residual is zero and its fill fraction is set to zero.

On the complete blowup of the cycle A–B–C–D–E–A, the two costs for fixed i are rᵢqᵢ₋₁ and rᵢqᵢ₊₁. Since ∑sᵢ=2, their equal-weight mean over all ten choices is

    (1/10)∑ᵢ(1/2−sᵢ)sᵢ = 1/50 − (1/10)∑ᵢ(sᵢ−2/5)².

The five-square deficit vanishes exactly at uniform group weights: sᵢ=sᵢ₊₂ gives qᵢ₋₁=qᵢ₊₃, and stepping by four reaches all five indices.

## Exact corrections on the physical graph

Compared to the five-cycle blowup, the original graph adds the edges (6,7) and (9,10), both between A and D. It omits (6,8), (9,5) between A and E, and (7,5), (10,8) between D and E. There are no further changes. Write

    T=w₆w₇+w₉w₁₀,   M_A=w₆w₈+w₉w₅,   M_D=w₇w₅+w₁₀w₈.

For groups j,k let K_{jk} be the mean of the products of their two fill fractions over the ten choices. Thus each K is directly computable from q alone. The following unrestricted upper bound holds throughout max sᵢ≤1/2:

    m ≤ 1/50 − (1/10)∑ᵢ(sᵢ−2/5)² + K_{AD}T − K_{AE}M_A − K_{DE}M_D.

In the stated neighborhood each qᵢ lies in [19/100,21/100], hence each pivot fraction lies in [8/21,12/19]. Of the ten halves, two fill A and D entirely and two fill one at the pivot and the other entirely. Each consecutive pair A,E and D,E only appears with one member as pivot and the other full, twice per pair. Consequently

    K_{AD} ≤ (2+2·12/19)/10 = 31/95,
    K_{AE}, K_{DE} ≥ (2·8/21)/10 = 8/105.

Now T≤PN and M=M_A+M_D=w₈P+w₅N. Since M≥q₄ min(P,N), it follows that q₄T≤max(P,N) M. Under max(P,N)<(152/651)q₄, whenever M>0 we get (31/95)T<(8/105)M. The original energy is therefore strictly below 1/50.

When M=0 the same inequality forces T=0. Each missing or extra edge then has a zero-weight endpoint, so after discarding zero-weight vertices the original graph is exactly a blowup of the five-cycle. Each half projects to the five group sums, and every such quotient half lifts proportionally. Nonuniform q gives strict inequality from the five-square deficit. At uniform q the minimum is exactly 1/50: by a transfer between fractional coordinates one can minimize at two full vertices and one half vertex, of which some pair is adjacent. Exactly one such occupied edge of cost 1/50 is attainable.

If only the four-label total S=P+N is available, then T≤S²/4 and M≥min(w₅,w₈)S give the simpler sufficient condition 0<S<(608/651)min(w₅,w₈). The stronger theorem above also applies at zero twin weights.

The companion `check_unrestricted_tube.mjs` uses the fixed original vertex masks to verify every missing and added edge, every feasible support/complement pattern of the ten selectors, the coefficients' multiplicities, and the exact rational constants. Its report is `unrestricted-tube.json`. No vertexwise invariance assumption enters the argument.
