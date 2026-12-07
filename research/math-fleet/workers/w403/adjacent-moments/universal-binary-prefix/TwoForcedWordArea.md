# Two forced ordinary words pay for the entire first exceptional window

This is a quantitative obstruction for the original W403 equality W₁(S)=W₃(T), in the positive exponent coordinates of @kamijyojapan's reduction. T is not assumed narrow. It may have any additional marks past the three windows used by the calculation. There is no periodic motif, congruence class, predetermined suffix, or hypothesis on the shape of S.

Let R=min T, n=|T|. Form the R-bit masks x,t,u of T in [R,2R),[2R,3R),[3R,4R), shifted to start at zero. Let s be the total number of runs of consecutive ones in these three separate masks; x is nonempty. Set V=Σ_{T∩[R,2R)}e, V₀=Σ_{T∩[R,R+⌊R/3⌋)}e, W=Σ_{t∈T,t≥2R}t. Let K=8s³+132s²+30s+2. Every collision obeys

    W ≥ 2V + (3/2)V₀ − R(256K+72s) − log₂((n+2)!).              (1)

The constants estimate the finite binary carries conservatively. The main point is the double return on the *whole* first window, even when its marks all lie near 2R, and the additional return on its first third. In particular, for any fixed ε>0, along collisions with W≤(2−ε)V and |T∩[R,2R)|→∞ one must have s=Ω_ε(|T∩[R,2R)|^{1/3}). The height and shape after 4R are unrestricted. Indeed W≤2V implies n≤3|T∩[R,2R)|, so the factorial term divided by R is O(log(n+2)). In the narrow problem earlier factorial/carry bounds are stronger than this cube-root corollary; the general remote-area and third-window conclusion is the new result.

As an example with no dictionary of allowed bits, if T⊆[R,3R) and at least 3R/4 of the low-window bits are marked, there cannot be collisions with s=o(R^{1/3}) as R→∞, regardless which positions in the high window are used. For cut sets of bounded tripling the required complexity is instead Ω(R/log R). The low density threshold can be decreased from 3/4 to any fixed value above 0.744365.

## Exact calculation through modulus 2^{4R}

Put M=2^R, y=(3x mod M), g=⌊3x/M⌋. The least ordinary and exceptional bits coincide by the odd single-mark coefficients. If z,w denote the next two ordinary masks on [2R,3R),[3R,4R), the exact relation is

    z+Mw ≡ f+M[x³−6gx+6xσ(x)+3xσ(y)+20κ(x)−2κ(y)−6xt+3u] mod M²,
    f=g+6x²−y²−6σ(x)+σ(y)+3t.                                 (2)

Here σ sends bit j to position 2j, κ to 3j. To verify this directly in the rising-factorial moment definition, the first three exceptional coefficients are 3,12,60 and the first three ordinary ones 1,2,6. For an input word v, 2e₂(v)=v²−σ(v), 6e₃(v)=v³−3vσ(v)+2κ(v). Singleton and pair comparison gives z≡f mod M. The bracket at the next comparison, before substituting, is 3u+12xt+60e₃(x)−2yz−6e₃(y). Substitute z≡f, y≡3x mod M only in that bracket and simplify. No bit above 4R−1 can affect (2); no assumption that a compatible full ordinary support exists was needed for this modular identity.

## A six-bit computation at every position

A finite bitstream v with runs can be written v=−Σ_j Δv_j 2^j, including the fall to zero after its last one. Its spreads are σ(v)=−Σ Δv_j 4^j/3 and κ(v)=−Σ Δv_j 8^j/7. Apply these formulas to (2), splitting every product into its individual endpoint terms, and keep the terms which have already started by bit i (0≤i<2R in the concatenated word). All terms are integral dyadic powers except σ(y) and the shifted κ terms. Thus, modulo integers, that partial phase is

    −a/3 + M(−20b+2c)/7,

where a=y_{⌊i/2⌋}, and for i≥R take b=x_{⌊(i−R)/3⌋}, c=y_{⌊(i−R)/3⌋}; before R take b=c=0. The congruences 4^j≡1 mod3 and 8^j≡1 mod7 make the partial endpoint sums telescope. This is why the third-denominator information in σ(y) survives through *both* ordinary windows.

At b=c the following settled densities hold (use zero as the lower bound for an integral phase):

| a | b=c | six-bit cycle population | density lower bound |
|---:|---:|---:|---:|
|0|0|0 or 6|0|
|1|0|3|1/2|
|0|1|2|1/3|
|1|1|4|2/3|

Indeed the settled word numerator mod 63 is 21a+162·2^R b. For b=1 the residues 36,9,18 have population 2; adding 21 gives 57,30,39 of population 4. Rotation does not change population. So the lower density is at least a/2+b/6. It is strictly greater on some positions. The first ordinary bitstream y differs from x at at most H=4 times the number of runs of x: after any run boundary j, continue with the new constant bit, making the represented integer lie in [−2^j,2^j). Its triple has settled to that same sign by j+2. Thus only two positions per boundary may differ. In particular at most 3H of the 2R positions have b≠c.

## Absolute finite errors

Write a_v=twice the number of runs of v. We have a_x,a_t,a_u≤2s and a_y≤10s by the carry estimate and the fact that one flipped bit can increase the number of runs by at most one. In (2) the cubic term costs at most 8s³ endpoint atoms; the quadratic terms 6x²,−y²,6Mxσ(x),3Mxσ(y),−6Mxt cost at most (4+100+4+20+4)s² atoms. The linear terms cost at most 30s, with another two atoms available for the carry/starting boundary. All coefficient magnitudes are at most 12; denominators divide 21. The count K allows separate atoms even when they start together.

At an anchor j let l_j=Σ_{k≤j}|c_k|2^{k−j} for all previously started summands c_k2^k. Then Σ_j l_j≤2Σ|c_k|≤24K. The numerator over 21 of the current rational value is bounded by 21·2^j l_j. Signed dyadic long division reaches a periodic state by j+5+ceil(log₂(1+l_j)). Thus all transient positions combined cost at most 54K (ceil(log₂(1+l))≤1+2l). Each fixed rational then settles to period dividing six, with at most six more positions of discrepancy per cell. The transitions of a,b,c have already been included as endpoints in σ(y),κ(x),κ(y); we retain them even if their coefficients cancel. These estimates apply to every suffix, since removing a portion of a cell does not increase its transient or partial-period bound. On every suffix of [0,2R), the sum of the concatenated bits therefore exceeds the sum of a/2+b/6 there minus 64K+3H. Summing suffixes multiplies this deficit by at most 4R for the physical weights 2R+i.

Every y_j contributes at i=2j,2j+1 with coefficient 1/2, or ≥2(R+j) in total weighted credit. Every x_j with j<⌊R/3⌋ contributes three positions at i=R+3j,R+3j+1,R+3j+2, with coefficient 1/6, or ≥(3/2)(R+j) in total. Hence the two subsequent ordinary windows contribute at least 2V_y+(3/2)V₀−4R(64K+3H), where V_y is the area of the first ordinary word. Adding that first word and using V_y≥V−2RH gives a surplus over V of ≥2V+(3/2)V₀−256RK−18RH. Finally the normalized leading moment comparison gives ΣS−ΣT<log₂((n+2)!), as detailed in [EditedPeriodicSupports.md](EditedPeriodicSupports.md). This proves (1).

For structured runs let P be the set of the scaled-down original endpoints in x,t,u, together with 0,R. The y endpoints belong to P+{0,1,2} (and possibly the final boundary R). Every endpoint atom in (2) is a sum of at most three members of P, with a bounded integer shift and an optional shift R. Hence the number k of distinct phase cells is O(|P+P+P|), regardless of coefficient collisions. Jensen's inequality applied to the l_j bound above improves the total count discrepancy to O(k[1+log₂(1+K/k)]+H). When |P+P+P|≤L s this is O_L(s log(s+2)). This gives the bounded-tripling version of the example.

## A concrete 3R window

For scaled j/R=z the required credit 2V+(3/2)V₀ gives each low mark cost (7/2)(1+z) on 0≤z<1/3 and 2(1+z) on 1/3≤z<1. The possible total remote cost in [2R,3R) is at most (5/2)R². At population density θ=3/4 choose price p=259/66. The minimum sum of these low costs divided by R² is ≥pθ minus the integral of the positive part (p−cost)_+, up to O(1/R) for the Riemann sum and the rounded third. Its value is (11/28)p²−16/9−7/4=5/2+35/1584. Thus (1) cannot hold with s³=o(R). In the same interior range of prices p=14(θ+7/3)/11, giving the exact limiting threshold θ=(11/14)√(1519/99)−7/3. A larger density only increases the lower bound.

The standalone exact replay greedily decodes 1,296 actual finite W₃ targets through four R-windows, then reconstructs the polynomial and all partial rational phases independently by endpoint expansion. It checks 94,608 partial residues/word prefixes, including 12,353 positions genuinely affected by the low tripling discrepancy. These checks support (2) and the finite phase calculation; the asymptotic result is the mathematical proof above. This is ordinary research and does not claim a complete registered proof.
