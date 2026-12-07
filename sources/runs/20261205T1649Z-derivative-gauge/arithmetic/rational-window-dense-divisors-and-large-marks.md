# Dense divisors in positive Euler windows and large marked primes

Take the ordinary independent prime prefix through H, a fixed reduced rational x=a/b in (0,1) unattained by any squarefree Euler ratio, and a fixed C>0. Write c/d=φ(m)/m in lowest terms, q=P⁺(d), t=d/q, and let W be the event |c/d−x|≤C/H. For each indicated strict exponent there is ν>0 such that the following quantities are O(H^(−ν)):

1. H Pr(W, t≤H^θ) for θ<13/42.
2. H Pr(W, t≤q^r) for r<13/29.
3. H Pr(W, q≥H^(143/206), t≤q^r) for r<5/11.

In particular the third statement covers the entire distinguished-prime range with exponent above 30/43. These are uniform finite-prefix estimates. The proof builds on rational-window-seventeen-fiftyfifths.md (blob 82ba4d17b4524dff9249964cd86f9f6e54e8b829), the 4/13 side-divisor note (8a81afdab0792c747234e7061cd5558c117435cd), and the quarter-power estimates recorded in the 2/7 audit (41a6ba59bd3cdc5507764a95ec4d664d7bab4d94).

## A dense-divisor lemma for a moving rational target

Use R_n=φ(n)/n. Let the reduced denominator of a rational α be Q≤H^(μ+o(1)); let z be squarefree with H^(ξ+o(1))≤z≤H^(σ+o(1)) and

    0<R_z−α≤H^(−γ+o(1)),   0<ξ<min(γ/2,γ−μ),  ξ>μ.

For the counting conclusion one may take z≥H^ξ, or a lower bound H^(ξ+o(1)) as above by decreasing ξ by an arbitrarily small fixed amount. Each loss is uniform in all input data. For z≥H^ξ, z has a divisor e with

    H^(ξ−μ−o(1))≤e≤H^ξ.

Indeed, take prime factors in increasing order and stop at the first partial product at least H^ξ. At every preceding partial product L<H^ξ with next prime p we have R_L≥R_z>α. The strictly positive rational difference is at least 1/(QL). Also R_L−R_z≤∑_{l|z/L, l prime}1/l≪log H/p. Since QL H^(−γ+o(1))=o(1), uniformly, we conclude p≤2Q L·O(log H). Set Δ=max(1,C₁Q log H) with a sufficiently large absolute C₁ (or enlarging it by a fixed constant depending on the polynomial size bound for z). Then p≤ΔL at each step up to and including the crossing.

We prove inductively that for each 1≤y≤L there is e|L with y/Δ≤e≤y. It holds for L=1. On adjoining p≤ΔL, preserve the old choice if y≤L. In the interval L<y<p use e=L, since y/Δ≤p/Δ≤L<y. If y≥p and y>L, then 1≤y/p≤L and multiplying an old choice for y/p by p gives the new one. The cases cover every y≤pL even if p≤L. Squarefreeness makes the new integer a divisor of pL. At the stopping product take y=H^ξ. This proves the claim, including the case of equality at the crossing.

For fixed α, put f=z/e. Then f≤H^(σ−ξ+μ+o(1)) and R_e belongs to an interval of length H^(−γ+o(1))/R_f=o(H^(−2ξ)). The elementary bound R_f≥1/(ω(f)+1) suffices. Distinct reduced rationals with denominator ≤H^ξ are separated by at least H^(−2ξ). Distinct squarefree e have distinct Euler ratios by successive cancellation of the largest prime in the union of two supports. Hence each f gives at most one e. The number of z in the indicated range is ≤H^(σ−ξ+μ+o(1)). In particular when μ<γ/2 and z is uniformly larger than H^(γ/2) by a power, this saves any fixed exponent below γ/2−μ. All applications below lie strictly in this range.

## Audit of the dyadic estimates on the cone s<β/2

We recall the exact data. Let k=bc−atq, h=gcd(c,q−1), v=(q−1)/h, Y=(at+k)/h, j=gcd(c/h,φ(t)), D=φ(t)/j, c1=c/(hj), G=gcd(c1,φ(v)), U=φ(v)/G, V=c1/G, F=DU. We have kY≠0, N=tv squarefree, and bVφ(N)=F(aN+Y). Write S,K,X for dyadic sizes of t,|k|,q−1; λ=XS/(HK)≫1, B≈X/(hG)≫1. Let the limiting base-H exponents of S,X,K,S/h,S/j be s,β,κ,ρ,μ. In every failure sequence covered below β is bounded below by a positive constant: W forces qt≫H since k≠0. We work at a limiting point with the strict inequality s<β/2.

All variables in the sieve, including shifts, are polynomial in (q−1)/h because h≪t and β−s>0. The exact-peeling nonresonance argument uses q≫t. The arithmetic-progression bound for bj|atv+Y uses (q−1)/h≫j, which follows from q≫t². Thus the normalized bound H^o(1)/(Bλ) applies to the putative bad dyad and gives B,λ=H^o(1). In particular

    κ=s+β−1,   M=β+ρ=log_H N+o(1),
    w=1−2s+2κ+ρ+μ,   Z=β−2s+ρ+μ.

The individual normalized label weight is ≤H^(−w+o(1)). The second quarter-power contribution has exponent (−1+2s−κ−ρ)/4=(s−β−ρ)/4<0. The first gives κ+ρ+2μ≤4s−1, or equivalently ρ+2μ≤3s−β. Therefore

    μ+ρ≤3s−β<s,     μ+ρ<β/2≤M/2,     Z−μ≥β−2s>0.

Also Z≤s, by ρ+2μ≤3s−β. These strict inequalities give all the power margins used in the centered N-divisor and side-divisor arguments. In particular F|Y|≪√N, |Y|=o(t), and an exact ordered-prefix resonance would force the last prime at least aN/|Y|≫t and |Y|≥at, an impossibility. The two-prime integer factorization is nondegenerate since min(bVφ(tu),aFtu)>F|Y| by μ+ρ<s. The difference M−μ−ρ−Z=2s−ρ−2μ≥β−s>0 bounds the residual translation in applying the positive-window lemma. No premise s<1/3 is needed inside the cone.

Retain the exact centered counting bound from the 4/13 proof. Its normalized exponent is

    Ec=−1/2+3s/2−3κ/2−ρ/2+μ/2+max(ρ,κ) ≥0

if such a bad dyad exists. The side-divisor bound removes, at a fixed power saving, all v having a divisor in [H^δ,H^(Z−δ)] for 3δ<Z and δ<Z−μ. The one-large-prime case is also negligible. In the remaining class the product u0 of v's primes below H^δ is <H^δ, and its other primes all exceed H^(Z−δ). The original two-prime bound, counting t directly, gives exponent E0+2δ, where

    E0=5s−2β−2ρ−3μ.

As in the 17/55 note, set z=t u0 and m'=N/z. We have z=H^(s+O(δ)+o(1)), and

    R_z−aF/(bV)=R_z(1−R_m')+FY/(bVN) ∈ (0,H^(−Z+δ+o(1))].

Positivity follows on multiplying through by bVN: bVφ(z)(m'−φ(m'))≥φ(z)≫F|Y|. If μ<Z/6, fix η with 0<η<Z/2−μ. Take δ arbitrarily small satisfying the side-divisor margins and η+μ<(Z−δ)/2. Choose ξ strictly between η+μ and (Z−δ)/2. Since μ<(Z−δ)/2 after shrinking δ, ξ<(Z−δ)−μ as required. Since Z≤s, the prefix crossing exists. The lemma with γ=Z−δ saves at least η for fixed D,U,V in counting z. Choosing these costs H^(2μ+o(1)), and z determines t|z in H^o(1) ways. The same two-prime count as before, with u/u0≤H^(M−s−2Z+2δ+o(1)) before factorization, gives E0+2μ−η+3δ. At fixed limiting exponents let δ decrease to zero, then η increase to Z/2−μ. When μ≥Z/6 simply retain the original bound. In both cases nonnegligibility requires

    2ρ+3μ+J ≤5s−2β,   J=max(0,Z/2−3μ).

The side-divisor and one-prime removals hold for each fixed admissible δ along the same bad dyad sequence. No endpoint value for η or δ was used.

## Optimization and marked consequences

Write g=β−2s. Since max(κ,ρ)≤κ+ρ, Ec≥0 first gives ρ+μ≥g. Thus Z=g+ρ+μ≥2g. Also μ+J≥Z/6. Consequently

    5s−2β ≥ 2(ρ+μ)+μ+J ≥ (7/3)(β−2s),

which rearranges to 29s≥13β. For the absolute-cap assertion t≤H^θ, we have β≥1−s from qt≫H, so θ<13/42 places the limiting point strictly inside s<β/2 and gives 42s≥13, a contradiction. For t≤q^r, r<13/29 directly contradicts 29s≥13β. Negative r or θ give empty events apart from irrelevant endpoint conventions.

The exact maximum in Ec improves the calculation for large q. If κ≥ρ then Ec≥0 is μ−ρ≥g. The original bilinear bound gives

    5s−2β≥2ρ+3μ≥5ρ+3g,  hence 11s≥5β.

If ρ≥κ then Ec≥0 gives ρ+μ≥g+2κ, and Z≥2g+2κ. Therefore

    5s−2β ≥ 2g+4κ+(2g+2κ)/6,
    29s ≥ 13(β+κ),    16s ≥13(2β−1).

For β≥143/206 this again yields 11s≥5β, including equality of the two linear comparisons at β=143/206. A dyad with t≤q^r, r<5/11, therefore cannot contribute normalized mass H^(−o(1)). Compactness yields the claimed uniform power saving for all three statements. The boundary r=5/11 and the absolute endpoint θ=13/42 are open.

The largest selected prime of a nonempty squarefree m survives in d, since it divides none of the p−1 in its numerator. Thus any distinguished mark p≥H^u forces q≥H^u. For fixed u≥30/43 and ε>0 the last estimate gives

    H Pr(W, some selected p≥H^u, d≤H^(16u/11−ε)) ≪ H^(−ν).

Indeed d≤H^(16u/11−ε) implies t≤q^(5/11−ε), as q≤H and q≥H^u. On a fixed signed shell separated from the center, |bc−ad|=bd|c/d−x| is comparable to d/H. Hence, apart from mass O(H^(−1−ν)), every such marked shell contribution satisfies |bc−ad|>H^(16u/11−1−2ε), allowing for fixed shell constants. At u=30/43 this lower exponent is 7/473 before the arbitrary loss. As u increases to 1 the exponent increases to 5/11. These exclusions apply unconditionally to the finite prefix. Using a separate conditional Palm transfer, one may restrict any corresponding positive tangent mass to the surviving arithmetic sector. These inclusions do not prove positive tangent mass or a derivative.
