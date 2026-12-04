# Uniform height obstruction on cyclic Fermat groups

This concerns the constructive five-term subproblem Cᵢ³=α+βt^(3i) with α,β>0, t>1. It gives an exact obstruction on a class of rational ratios of unbounded height. It also gives a height-effective finite algorithm on every fixed rank-one, torsion-free Fermat fiber. It does not disprove the unrestricted 3×3 problem.

## Linked Fermat points

Write T=t³ and S=1+T. For a progression with four or five terms, adjacent triples give

    Pᵢ=(Cᵢ₊₂/Cᵢ₊₁,t Cᵢ/Cᵢ₊₁) on E_S: X³+Y³=S.

This follows from Cᵢ₊₂³+TCᵢ³=SCᵢ₊₁³. Consecutive points have X(Pᵢ)Y(Pᵢ₊₁)=t. Both coordinates are strictly between 1 and t since 1<Cᵢ₊₁/Cᵢ<t. Conversely, two positive points (x,y),(u,v) with xv=t and 1<x<t give the four terms (y/t,1,x,ux). Their cube differences have ratio T and both coefficients α,β are positive. Three compatible points give five terms.

The Fermat identity is [1:−1:0]; negation exchanges X,Y. At any nonzero rational point write w=(X³−Y³)/S. The pivot R=(t,1) has 0<w₀=(T−1)/(T+1)<1. The condition that both coordinates of another point lie in (1,t) is |w|<w₀. The product condition between successive points, with ordinates v,w, is

    (1+v)(1−w)=δ,   δ=4T/(1+T)²=1−w₀².

Thus w=M(v)=1−δ/(1+v).

## Explicit absolute heights

The ordinate maps Dₙ(w)=w([n]P) are the multiplication maps on the ordinate of Y²=X³+1. The map from E_S to this cubic is given in reciprocal_gluing.md. Its duplication map is

    D₂(w)=(w⁴+18w²−27)/(8w³).

Write H(a/b)=max(|a|,|b|) for coprime integers, h=log H. For primitive a,b the gcd of F=a⁴+18a²b²−27b⁴ and L=8a³b divides 216. A prime dividing b cannot divide F. For 3 dividing a and not b, v₃(F)=3, and no other odd prime dividing a divides F. At 2 either a,b are both odd and v₂(L)=3 or F is odd whenever 2|L and a,b have opposite parities. All common factors are accounted for.

With H=H(a/b) one has H⁴≤max(|F|,|L|)≤46H⁴. For the lower bound, if both |a| and |b| are at least H/2, use 8|a³b|≥H⁴. If |a|<H/2, then |F|≥H⁴(27−18/4−1/16). If |b|<H/2, divide F by a⁴ and use 1+18u−27u²≥1 for u=(b/a)²≤1/4. The upper bound follows by summing absolute coefficients. Telescoping the resulting height inequalities gives

    −log(216)/3 ≤ ĥ(w)−h(w) ≤ log(46)/3,
    ĥ(w)=lim 4⁻ʲ h(D₂ iterated j times at w).

The canonical height is even and ĥ(Dₙ(w))=n²ĥ(w), since Dₙ commutes with D₂ and has degree n². The zero height points are the preperiodic ordinates. The crude lower bound ĥ(w)≥log(7/6) applies to every wandering rational w. For H≥7 this is immediate. For H≤6 one duplication proves it by exact comparison at the 42 remaining projective points after 0,∞,±1,±3, all preperiodic, are removed. Both fixed_t_heights.py and algebra/reciprocal_audit.py verify the finite statement.

There is a stronger absolute lower bound for a wandering ordinate of a rational Fermat point. Express X/Y=a/b with coprime signed nonzero integers, giving w=(a³−b³)/(a³+b³). Now H(w)=(|a|³+|b|³)/g where g=1 or 2. For H(w)≥21 the displayed height bound yields ĥ(w)≥log(7/2). At smaller height, |a|,|b|≤3; the only absolute values outside the preperiodic set are 7/9,9/7,13/14,14/13. Three exact duplications give H(D₂³(w))/6≥(7/2)⁶⁴ in each case. Thus

    ĥ(w(G)) ≥ log(7/2)

for every rational nontorsion Fermat point G, independently of S.

If δ=a/b in lowest positive terms, a matrix for M is (b,b−a;b,b). Both its major row sum and that of its adjugate are at most 2b. It follows that |h(M(v))−h(v)|≤log(2b). Since w₀ is in (0,1), the denominator b of 1−w₀² equals H(w₀)² exactly. Thus for two linked points P=[n]G, Q=[m]G, setting h_G=ĥ(w(G)),

    |n²−m²|h_G ≤ 2 log H(w₀) + log 2 + log(216·46)/3.       (1)

## Finite universal test for a specified pivot index

Suppose the linked points and R belong to a common infinite cyclic subgroup, with R=[±k]G, k>0. This includes every torsion-free rank-one fiber, and even some configurations on higher rank fibers. Since log H(w₀)≤k²h_G+log 6, (1) gives

    |n²−m²| ≤ 2k²+5.                                           (2)

The integer rounding follows from 72³·9936 < (7/2)¹⁸ and h_G≥log(7/2).

There are three linked points in a five-term progression. At least one of its two links must have |n|≠|m|. If |n|=|m| on both, each successive point is either equal to its predecessor or its negative. Equality would give XY=t, hence {X³,Y³}={1,T}, contradicting strict interior. Each link must therefore swap the coordinates. Then both X² and Y² equal t, giving T+1=2√T and t=1.

For a link with different absolute indices, the largest absolute index is at most k²+3 by (2). Neither absolute index equals k because the pivot lies on the boundary. Neither can be 2k, and one cannot be twice the other, since for |w|<1 one has

    D₂(w)²−1=(w²−1)(w²−9)³/(64w⁶)>0

whenever w≠0, and w=0 maps to infinity. Choose the sign of G so z=w(G)>0. All links satisfy the exact univariate equation

    (1+Dₙ(z))(1−Dₘ(z))=1−Dₖ(z)².                              (3)

Taking (n,m) to (−m,−n) preserves (3), so both signs of each index and 0<|n|<|m| cover all candidates. The orbit can correspond to a positive-coefficient progression only if 0<|Dₖ(z)|<1, both |Dₙ(z)| and |Dₘ(z)| are smaller, and (1+z)/(1−z) is a rational cube. For k=1,…,6 the finite list from (2) was completed by nfroots on the exact numerator in (3). There were 4,12,32,84,152,264 nonidentity equations respectively. No candidate satisfied the strict interior conditions. Across all 548 equations the only rational roots were among 0,±1,±3. The full source and per-index logs are pivot_index.gp and pivot_index.log. There is no bound on t, z or the primitive point height in this exclusion.

**Consequence.** A positive five-term construction cannot use three linked points and a pivot sharing a cyclic subgroup in which the pivot has index at most six. In particular, on any torsion-free rank-one E_S, the pivot would have to be at least seven times a generator, up to sign.

## Independent fixed-ratio classifications, including four terms

All reduced t=m/n>1 with m≤12 were checked on the integral curve y²=x³−432(m³+n³)². Eighteen have rank-one upper and lower PARI bounds and trivial rational torsion. For each of these eighteen curves we compute a complete finite index bound for any four-term progression. The pivot Weierstrass point is

    (12(m³+n³)/(m+n),36(m³+n³)(m−n)/(m+n)).

Use it as prospective generator except for t=5/4, where the point (756,20412), corresponding to Fermat coordinates (6,−3) on X³+Y³=189, doubles to the pivot. The upper bound ĥ(w(P))≤log H(w(P))+log46/3 and the lower bound log(7/6) for any primitive generator bound the possible index of each prospective generator. For every prime ℓ up to that index bound, the program exhibits a good prime p≡2 mod 3 such that ℓ|p+1 and [(p+1)/ℓ]P remains nonzero on the reduced curve. Its order is p+1, by bijectivity of cubing over Fₚ, so this certifies global indivisibility and proves saturation. Every comparison is performed with rational integers.

With the resulting verified generator, three exact duplications give h_G≥(log H(D₂³(w(G)))−log6)/64. Substitution in (1) bounds each unequal absolute index by at most 5 across these examples. The two equal-index possibilities are XY=t, which is degenerate, and X²=t. The latter tests t for a rational square, and then tests 1+t³−(√t)³ for being a rational cube directly. No nontrivial four-term progression exists for any of the eighteen ratios. The raw rank and generator certificates, index bounds, and exact enumeration are in fixed_t_ranks.gp, fixed_t_ranks.log, fixed_t_heights.py and fixed_t_heights.log. The rank-two or larger ratios in the same numerator range remain outside this fixed-ratio result.

Reproduction with PARI/GP 2.17.2, Python 3 and SymPy, from this directory:

    gp -fq -s 256M pivot_index.gp
    gp -fq fixed_t_ranks.gp > fixed_t_ranks.log
    python fixed_t_heights.py
