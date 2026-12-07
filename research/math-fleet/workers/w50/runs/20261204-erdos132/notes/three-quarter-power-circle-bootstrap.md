# A circle with n^(3/4+η) sites and the number of occupied radii

Fix 0<η<1/4. For all sufficiently large n depending only on η, suppose an n-point planar set contains h≥n^(3/4+η) points on a circle with center O. Write D for its number of distinct positive distances and R for the number with unordered multiplicity at most n. If R≤n, some positive-radius circle about this same O contains at least n/100 sites. The fixed-density radius-pair theorem therefore gives an absolute constant C, independent of η, such that D−R≤C and there are at most three occupied positive radii for all sufficiently large n. With three such radii their occupations differ by at most C. With at least two positive radii, the unconditional estimates are R≥3n/4−C and R≥(n+h)/2−C. With just one positive radius and optional center, R≥n/2−C.

This strengthens the circle occupancy hypothesis used in the W50 density results. It uses the treatment of unequal-radius collisions introduced by Sheffer, Zahl and de Zeeuw together with the later incidence theorem of Sharir and Zahl. The argument below includes the two-base-radii version required for its weighted count. [A. Sheffer, J. Zahl and F. de Zeeuw, *Few distinct distances implies no heavy lines or circles*, §4](https://arxiv.org/abs/1308.5620) · [M. Sharir and J. Zahl, *Cutting algebraic curves into pseudo-segments and applications*, Theorem 1.3](https://arxiv.org/abs/1604.07877)

## Collision energy for two prescribed base rings

Translate the common center to 0. Consider two fixed positive base radii r,s, possibly equal, with b and c occupied sites respectively. For arbitrary noncentral anchors p,q∈A, only count quadruples (x,p,y,q) with x on the first base, y on the second, |x−p|=|y−q|, and distinct unordered types {r,|p|}≠{s,|q|}. Write Q for their number. The estimate below is uniform in r,s and in the positions and choices of sites:

    Q ≪ε (bc)^(1/2)n^(7/4+2ε) + (bc)^(2/3)n^(4/3) + bc + n².

Write x=rX,y=sY with X,Y of modulus one. An anchor pair determines a complex Laurent equation

    F = D₀ + aX + b′X⁻¹ + c′Y + dY⁻¹,
    D₀=r²−s²+|p|²−|q|²,
    a=−r conjugate(p), b′=−rp, c′=s conjugate(q), d=sq.

All four variable coefficients are nonzero. Multiplying by Y gives a primitive quadratic in Y over ℂ[X,X⁻¹], with nonzero constant leading and trailing coefficients. Its discriminant multiplied by X² factors into

    (aX²+(D₀−2sqrt(c′d))X+b′)(aX²+(D₀+2sqrt(c′d))X+b′).

The quadratics have no common zero: their difference is a nonzero multiple of X and b′≠0. If the discriminant were a square in ℂ(X), unique factorization would require both quadratic polynomials to have double roots. Their two discriminants would vanish, giving (D₀−2sqrt(c′d))²=(D₀+2sqrt(c′d))²=4ab′. This forces D₀=0 and ab′=c′d. In geometric terms both r²+|p|²=s²+|q|² and r|p|=s|q| would hold, so the two unordered pairs of positive radii would be equal. The permitted F is therefore irreducible in the complex Laurent ring.

If two permitted F define the same complex curve, their irreducibility and common monomial support force their coefficients to be proportional by a nonzero scalar. Complex conjugate pairing of the coefficients makes this scalar real, say t, and comparing the two angle directions gives p′=tp, q′=tq. The comparison of constants is

    (t−1)(t(|p|²−|q|²)−(r²−s²))=0.

Unless r=s and |p|=|q|, there are at most two such t. The excluded case has identical unordered radial types. Consequently any curve is produced by at most two of the anchor pairs.

Choose a real rational angular coordinate on each unit circle avoiding the one missing real point on its finite base set. In coordinates u,v the cosine and sine are (1−u²)/(1+u²), 2u/(1+u²) and the analogous expressions for v. After clearing (1+u²)(1+v²), the curves have degree at most four. They belong to a fixed projective linear family of dimension at most four: there are only the five coefficients of 1,cos θ,sin θ,cos φ,sin φ. This linear space can be enlarged to projective dimension four if needed. No new common curve component appears on clearing denominators. For instance at u=i or −i the numerator from the nonzero real vector p is a nonzero complex scalar times 1+v², so neither vertical line is a component. The same argument covers v=±i with q. Away from those lines the angular chart is birational; common components would already be common complex Laurent components. Real finite point incidences count all the original quadruples, up to the curve multiplicity of two.

Apply Sharir–Zahl Theorem 1.3 for a four-dimensional algebraic family of bounded complexity to the bc Cartesian parameter points and the ≤n² distinct curves. The first incidence term is |points|^(1/2)|curves|^(7/8+ε), the second is |points|^(2/3)|curves|^(2/3), and the final terms are the two input sizes. This proves the displayed estimate. The earlier Wang–Yang–Zhang bound (Theorem 2.3 of the Sheffer–Zahl–de Zeeuw paper) gives (bc)^(4/7)n^(12/7)+bc+n², which already suffices when h≫n^(5/6).

If b,c≥c₀ n^(3/4+η), with c₀>0 fixed, choose ε=η/4. Then Q/(bc)=o(n), uniformly over the classes with these size bounds. Indeed the first term after division by bcn is Oε(n^(3/4+2ε)/(bc)^(1/2)), and the other terms after division also vanish.

## Find several large rings or one absolute-density ring

Under R≤n the pair budget yields D≤3n/2. Suppose every ring has fewer than n/100 sites. For the ring with h sites take all n′ outside sites of positive radius, excluding the core itself. Then n′≥0.98n for large n. Let E count the quadruples of equal length formed by two of its hn′ ordered core-to-outside edges, allowing an edge paired with itself. All these edges have positive length. Cauchy–Schwarz gives

    E ≥ (hn′)²/D ≥ 0.6 h²n.

By the two-base estimate applied with r=s and b=c=h, at most o(h²n) of E have anchors on different rings. For a fixed outside ring j of cardinality n_j, each given length occurs at most 2min(h,n_j) times between the two rings, by degree at most two on either part. Its contribution to the equal-ring energy is therefore at most 2min(h,n_j)h n_j. Summing this over rings with n_j<h/16 gives at most h²n/8. For n large the rest must contribute at least h²n/4, so at least n/8 outside sites lie on rings with n_j≥h/16. As all such rings have size below n/100, at least six distinct ones are available.

Select six of them as base rings. Let N be the total population of all other positive rings. Since the selected ones have size below n/100, N≥0.93n for all sufficiently large n. For selected i and outside positive ring j write W_ij(d) for the number of ordered edges from ring i into ring j of positive length d, and put w_ij(d)=W_ij(d)/(2n_i). Then 0≤w_ij(d)≤1, and

    Σ_d Σ_j w_ij(d)=N/2 for each selected i.

All ordered choices (i,j) correspond to distinct unordered radial types, since the first index was selected and the second must lie outside that collection. For each d apply the elementary union bound from below

    1_{d realized} ≥ Σ_α w_α(d) − Σ_{α<β} w_α(d)w_β(d).

It follows, for example, by viewing the weights as probabilities of independent events and using the first two inclusion–exclusion terms. For base indices i,k, the sum of cross-products for distinct types, including across all relevant j,l and d, is at most Q_ik/(4n_i n_k). The two-base estimate gives o(n) here because each selected population is at least h/16. There are only 36 ordered choices of i,k. Upon summation,

    D ≥ 3N−o(n) ≥ 2.79n−o(n),

contradicting D≤1.5n. Therefore a ring of size at least n/100 exists. The previous unordered radius-pair argument with fixed δ=1/100 supplies all stated absolute-error consequences. [Ring comparison, multiplicity and occupation proof](https://github.com/tharunekam/math-work/blob/1b571686f2aea4290797f5e14bdeefa7d09f8aa3/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/rare-distances-by-unordered-radius-pairs.md)

## Equality models for two and three radii

Take an odd order h=2m+1 and M≥1 concentric regular h-gons with common angular orientation and radii ρ_i=t^(3^i), where t>1 is transcendental and i=0,...,M−1. Each internal ring has m positive distances and each pair of distinct rings has m+1. Different unordered types have disjoint spectra. In fact the positive internal squared distances are positive real algebraic coefficients times t^(2·3^i). A cross-ring squared distance contains the two pure powers t^(2·3^i) and t^(2·3^j), with coefficient one at each, and at most one mixed power t^(3^i+3^j). The pure exponents and all mixed exponents of distinct pairs are distinguished by their base-three expansions. Transcendence of t makes numerical equality equivalent to a polynomial identity over the algebraic coefficients. As a single type has degree at most two, all the distances are rare. Thus

    n=Mh,       R=M m+binom(M,2)(m+1).

At M=2 this gives R=floor(3n/4). At M=3 it gives R=n for three exactly equally populated radii. These examples check both the three-quarter coefficient and the three-radius endpoint. The circle-plus-far-axis-site family in the linked note attains R=h when n=h+1.

The analytic incidence inequalities and number-theoretic input in the predecessor note are used here as published mathematical results. This file is a mathematical proof, not a stock Lean receipt for the incidence theorem.
