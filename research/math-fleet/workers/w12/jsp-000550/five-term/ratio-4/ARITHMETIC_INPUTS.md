# Archimedean arithmetic for product ratio four at length five

Put F(X)=X(X²−1)(X²−4), with earlier center x≥3 and later center y>x. The equation for this ratio is F(y)=4F(x). This note establishes the explicit inputs to the abelian-logarithm bound for this equation. A bound reduced below the exact enumeration range belongs to the separate analytic and lattice calculations.

## Signed curve, real pole and Kummer height

With t=y/x, the curve and signed ordinate are

    z²=D(t)=9t⁶+64t⁵−200t³+64t+144,
    z=2(t⁵−4)x²−5(t³−4)=5(t³−4)−8(t−4)/x².

The two infinities O± have z/t³→±3. Since F(2x)−4F(x)=4x(x²−1)(7x²+2)>0 and F is increasing for x≥3, the slope is in (1,2). Let α=4^(1/5)>0. Then t⁵−4=5(t³−4)/x²−4(t−4)/x⁴ and the mean-value theorem gives |t−α|<5/x². For x≥100 the interval from α to t lies in [1,3/2], since α<4/3. On it |D′|<3500. Also D(α)=25(α³−4)²>25 because α³<3. Thus D>1 on the entire interval. The signed ordinate z differs from the negative 5(α³−4) by less than 200/x². The short signed integral v of dt/z and t dt/z from Pα=(α,5(α³−4)) to P=(t,z) satisfies

    0<|v₁|<5/x²,     |v₂|<8/x².

Direct integer enumeration gives no solution with 3≤x<100. The formal center (1,2) that survives congruence tests has x below the admissible range.

For the difference class D_P=P−O+, let hκ denote the original standard Kummer height. Taking the limit of the polar formula at O− gives the projective coordinates (0:1:t:64t²+18t³+6z). Scaling by x³ gives

    (0,x³,x²y,64xy²+48y³−120x³−48y+192x).

Since y<2x, the maximum is less than 800x³, so hκ(D_P)≤3log x+log800. In particular the integral denominator of t need not equal x for this bound.

The coefficient four curve and the coefficient 3/2 curve are not geometrically isomorphic. For the binary sextic with ordinary polynomial coefficients c₀,…,c₆, the scalar (Σ(−1)^i c_i c_(6−i)/binom(6,i))⁵/disc(D) has the same value under scaling and linear fractional reparametrization; numerator and denominator have degree ten and determinant weight thirty. It equals −20511149/3519929596723200 here and +20511149/74490745651200 at 3/2. This also excludes reuse of the period matrix by a quadratic twist of that curve.

## Basis, pole trace, and algebraic independence required by Gaudron

The basis below lists the finite points with their O+ subtracted.

| j | G_j | Coordinates in the Magma basis |
|--:|---|---|
| 1 | (−1,15) | (−1,0,−1,−1,0) |
| 2 | (1,9) | (−1,1,0,0,0) |
| 3 | (−2,12) | (−2,0,−1,0,0) |
| 4 | (2,36) | (−3,1,−1,−1,−1) |
| 5 | O−−O+ | (−3,1,−1,−1,0) |

The matrix determinant is one. The default-unconditional Magma run of basis4.m returned a full rank-five, torsion-free group with both completeness flags true and full index one for the sampled point list. The five displayed rows alone show this smaller geometric list is a basis. The independent two-descent is in ../../c/ratio4/RANK_AND_DYADIC.md.

The relation D(t)−25(t³−4)²=−16(t⁵−4)(t−4) shows that z−5(t³−4) has six simple zeros, at R=(4,300) and the five conjugates of Pα, and a pole of order three at both infinities. The field of α has degree five because it equals ℚ(2^(1/5)), with 2^(1/5)=α³/2. Therefore

    Tr(Dα)=3G₅−(R−O+)=−G₁−G₂−G₃+G₄+3G₅.

The trace has coordinates (−8,3,−2,−3,−1) in the original Magma basis. Independent finite arithmetic in trace.gp excludes rational torsion via the good Jacobian orders 143,197,1005 at 7,11,29: for each possible torsion prime at least one of these is coprime to it at a different residue characteristic. At 29, changing to s=1/(t−23), w=z s³ gives [201]Tr(Dα)=(s²+12s+1,15s+9) of exact order five. Since 1005 annihilates J(F₂₉), the trace cannot be five times a rational class. Hence for every rational class Q, Dα−Q is nontorsion, by tracing a putative torsion difference.

The S₆ endomorphism certificate gives geometric simplicity of J. On J⁸ the integer row (n₁,…,n₅,−1,m₁,m₂) is split and sends the eight endpoints 2G₁,…,2G₅,2Dα,0,0 to the nontorsion point 2(D_P−Dα). The subgroup transversality, quotient Arakelov height and distance to the graph are exactly as in ../ratio2/nonmatching/gaudron-review/REVIEW.md. For Gaudron (14) use g=16, t=2, y=1, D=5, eight factors of dimension two and H=0; the factor c₈ is 180^2106.

## Explicit arithmetic constants

The duplication process uses the pruned degree-four interpolation proof in ../ratio32-arch/ARITHMETIC_INPUTS.md. It now yields 208 distinct exact Kummer sample pairs, a 135-dimensional row space in the 136 pruned slots, and four verified quartic coefficient one-norms

    104810544, 349058340, 245296836, 22558237953.

The geometric duplication system has no base points. The integer coefficients bound finite-place growth, and the largest one-norm bounds archimedean growth. Thus hhat_(2Θ)(Q)−hκ(Q)<8 on every algebraic point. These are the coefficients and branch curve for ratio four.

Using ℚ(α) with α⁵=4 integral and |α′|<4/3 at all conjugates, the exact power-basis coefficient bounds for the Kummer height of 2ʲDα, 1≤j≤5, are (35,182,721,2924,11748) times log2. It follows that hhat(2Dα)<(11748log2+8)/256<32. The five controls satisfy hhat(2G_i)<17.

The Magma V2.30-1 run on this original integral model returned 9.54729567534579757230069478810 as the global upper bound on hκ−hhat for rational classes; the second reported number is the separate archimedean constant. The exact interval calculation uses 25 as a conservative upper bound. It calculates primitive hκ bit lengths at 128G_i and 128(G_i+G_j), then bounds the canonical Gram matrix using (b log2−25)/16384 and ((b+1)log2+8)/16384. Positive principal minors after subtracting the error row sum give λ_min>1/50. Hence

    ||n||₂² ≤ 50(3log x+log800+8).

For the stable Faltings bound the six roots t_i have |t_i|<24 at every embedding by the Cauchy estimate. The numbers 9t_i are algebraic integers since 9⁵D(T/9) is monic integral. In the same Thomae/Pazuki computation as ../../root/arch-height/NUMERIC_ENDPOINT.md, each archimedean root difference is bounded by 432; therefore h_Θ≤(12/8)log432+log4<11. Pazuki's Corollary 1.3 gives |h_F|≤2(11+96log16·log13)<1500, in Gaudron's normalized metric. This supplies the arithmetic part of (9); the polarized norms of the fixed real log vectors require their own enclosure.

## Replay

Run python replay.py --gp /absolute/path/to/gp with PARI/GP 2.17.2. It reproduces every exact native finite, duplication and height receipt. The two Magma bounds and group completeness flags are retained together in magma-full.txt. The program uses the same rational quartic reconstruction routine as ratio 3/2 with a temporary copy beside its own input; every row, CRT coefficient and proof of the kernel dimension is recomputed.

Primary references: [Gaudron's Theorem 3.1](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf), [Kummer duplication](https://doi.org/10.1112/S1461157008000156), [explicit true/fake descent](https://math.mit.edu/~poonen/papers/descent.pdf). The analytic height normalization and Pazuki references are recorded in the coefficient-two numerical endpoint.
