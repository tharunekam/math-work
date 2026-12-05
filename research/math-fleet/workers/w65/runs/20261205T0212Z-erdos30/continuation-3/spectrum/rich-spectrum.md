# Almost every relative phase loses linearly for every common cut

Let q=2^e with e odd, V=q²−1, and G=ℤ/V. Fix a primitive element of the quadratic field and let D be the logarithms of the relative trace-one line, E=5D, C(t)=|D∩(t+E)| and R={t:C(t)=3}. As q grows, **all but O(q) relative phases a** satisfy the following uniform conclusion. For every b and every integer Sidon set A inside [0,4(q+2)²−1] whose residues belong to (b+D)∪(b+a+E),

    |A| ≤ 2q − q/70000.

The exceptional proportion is O(1/q). The theorem covers any placement or thinning using these two shifted pools. Four separately chosen chart phases remain outside its scope. The estimates below are deterministic.

## Spectrum of the three-point shifts

Write F=𝔽_q and L=𝔽_(q²). Choose θ∈𝔽₄ with θ²=θ+1. Its q-th power is θ+1, so the trace-one line is θ+F. In the basis 1,θ its fifth-power image is

    (X,Y)=(1+x⁵, 1+x⁴+x),   x∈F.

As a scalar varies over L*, its multiples of θ+F are exactly the affine F-lines avoiding the origin. In fact the stabilizer is trivial, and both sets number q²−1. The image under fifth powering has at most one point on every line through zero, since the original points have different F*-cosets and gcd(5,q²−1)=1. Thus R corresponds to the scalar lines meeting the curve in three points. The shift parameter can invert the line scalar; inversion merely conjugates the Fourier character.

For direction X+hY=c, translating x=y+h gives

    c=B_h + y⁵ + (h⁴+h)y,      B_h=h²+h+1.

The h=0,1 slopes have no three-point lines because fifth powering permutes F. The vertical coordinate Y=c has at most two points because the fixed field of x↦x⁴ on F is 𝔽₂. For every other h let v⁴=h⁴+h and K={k∈F: z⁵+z=k has three roots}. The rich intercepts are exactly c=B_h+v⁵k for k∈K. They are all nonzero by the origin-line observation. The earlier Gold intersection count gives |R|=(q−2)²/6, hence |K|=(q−2)/6 for q>2.

For a nontrivial character χ of L*, let ψ be its restriction to F*. In each direction, the scalar giving intercept c is c times the scalar giving intercept 1. Put U_h=B_h/v⁵. An elementary cancellation is decisive:

    U_h⁴ = (h²+h+1)⁴/(h⁴+h)⁵ = 1/[(h²+h)⁵(h²+h+1)].

Every U-value has at most 12 preimages, by the degree of the denominator. If ψ is nontrivial, extend ψ by zero at zero. For T(u)=∑_{k∈K}ψ(u+k) one has exactly

    ∑_{u∈F}|T(u)|² = q|K|−|K|².

The diagonal correlations are q−1; a distinct pair contributes −1 because u↦(u+k)/(u+k′) permutes F∖{1} when the pole is removed. Each ordinary direction contributes a unit times T(U_h), with the unit accounting for both the direction scalar and v⁵. Cauchy–Schwarz bounds the squared absolute value of the total by

    12(q−2)(q|K|−|K|²).

If ψ is trivial, χ is a nontrivial character of L*/F*. The q+1 direction scalars represent every quotient element once. Each ordinary direction contributes the same |K| times its character, and only three directions are omitted. Thus the Fourier coefficient is at most 3|K| in absolute value. Altogether the nontrivial unnormalized Fourier coefficients of the indicator of R are O(q^(3/2)), uniformly in their order.

## Short symmetric pairs and the physical cut

More generally write δ=|R|/V, B=max_{k≠0}|R̂(k)|. For any consecutive interval J in G, define

    S(a)=∑_{r∈J} 1_R(a−r) 1_R(a+r).

The root mean square over a of S(a)−δ²|J| is O(B log V). To see this, put F₀=1_R−δ. For a character χ_ℓ and |H|≤1, the sum ∑_r χ_ℓ(r)F₀(a−r)H(a+r) equals χ_ℓ(a)[(F₀χ_−ℓ)*H](2a). Doubling permutes G. Every Fourier coefficient of the modulated balanced factor is bounded by B, so Plancherel bounds the root mean square by B. The same estimate holds with the balanced factor in the second position by replacing r with −r. Expand the two copies of 1_R around δ, equivalently using F₀·1_R+δ·F₀ for the error. The interval's normalized Fourier coefficients have absolute sum O(log V) by the geometric-series bound; the triangle inequality gives the claim. The following localization gives a stronger criterion for the one-sided lower bound used here.

Take L=floor(V/288) and J={1,…,L}. Put h=floor(L/32), P={1,…,L−h+1}, Q={0,…,h−1} and w=(1_P*1_Q)/h. Then 0≤w≤1_J and ∑w=|P|≥31L/32. Parseval and Cauchy–Schwarz give ∑|ŵ|/V≤√(|P|/h)=O(1). The same modulated-convolution estimate therefore bounds the root mean square of the weighted count about δ²|P| by O(B), with no logarithm. For any R of density tending to 1/6, the condition B=o(V) is enough to give the desired charge density for almost every a. Here B=O(q^(3/2)), so Chebyshev's inequality excludes only O(q) choices of a when the error allowance is V/100000. The unweighted count S(a) dominates the weighted count pointwise. Remove r∈(q+1)G at cost O(q). The remaining r require eight distinct ordered typed residue pairs: each Bose pool supplies one and the opposite cross-pool orientations supply three each.

Uniformly in a,b, at most (4/288²+o(1))V of these r can have a base-representative difference r−V. Indeed these wrapped pairs join the first |J| and last |J| positions. Either Bose pool has q/288+O(√q log V) points in each end interval, by Fourier inversion and its relative-difference bound |D̂(k)|,|Ê(k)|≤√q at nontrivial k. Each typed pair gives only one r. Subtracting this product leaves more than V/30000 charged residues for all sufficiently large q, since

    (31/32)/(36·288)−4/288²−1/100000 = 15/331776−1/100000 > 1/30000.

For completeness, assign every retained site of the first 4V positions to one available typed label, then choose one physical representative for each represented label. For any charged r, at least one of its eight pairs has an absent endpoint. Otherwise the ordinary ruler must realize eight distinct signed differences equal to r modulo V, yet the extreme value r−4V requires a wrapped base difference and only seven other signed values fit. A missing label accounts for at most 2q−1 charged r because 0<r<V/2. More than V/[30000(2q−1)]≥q/60000 labels are therefore missing. Extra physical copies of a label use distinct positive period differences V,2V,3V and contribute at most three sites. The final 16q+20 sites support at most 1+√(32q+40) further marks, by distinctness of their positive distances. The two error terms are eventually smaller than q/60000−q/70000, proving the stated estimate for all common cuts b.
