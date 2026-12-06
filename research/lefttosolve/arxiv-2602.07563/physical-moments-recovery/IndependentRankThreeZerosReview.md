# Independent check of the rank-three nearest zero

All statements in the [reviewed source at 3976b8a6](https://github.com/tharunekam/math-work/blob/3976b8a639e9a28440c636966688fae3630ba0af/research/lefttosolve/arxiv-2602.07563/physical-moments-recovery/RankThreeZeros.md) pass mathematical review. The reviewed Git blob is `3092dd4fd015f253898edcee1f7282cc872646ec`. I verified the claims without participating in the original derivation of the nearest-zero characterization.

## Location, simplicity and cancellation

For N=mn and x in (0,1/2), the logarithmic derivative of J(xN)/(xN)² is the sum of four strictly negative terms, one from each numerator factor and −2/x from the denominator. Thus its unique crossing of one has nonzero derivative. For complex t with |t|=xN, each factor of |J(t)| is bounded below by its value at the positive xN. Equality in the first factor |N−2t| occurs only at t=xN. This proves both strict exclusion inside the circle and uniqueness on the boundary. It also proves simplicity of the positive zero. Increasing either board size increases the real comparison strictly at fixed x, establishing the stated minimizer at m=n=3.

I verified each of the four numerator evaluations at the candidate poles by exact rational interpolation. After substitution, both sides are polynomials of degree at most three in each of m and n independently. For each identity the 16 evaluations on {3,4,5,6}² matched, giving 64 equalities; this grid uniquely determines all four bivariate polynomials. The signs hold on all feasible integer boards by the factorizations in the note. Transposition and multiplicity preserve the conclusion. I separately expanded the 3-by-3 cubic, obtained an exact ratio of 50/49 at 7/18, and checked the normalized-to-physical rescaling.

## Finite error and a second uniform term

Use the original notation N=mn, d=1/2−r, A=1/2−1/m, B=1/2−1/n, D=Nd and D₀=1/(8AB). The factor identity D/D₀=f(d) with f(d)=(1−2d)²A/(A+d)·B/(B+d) is exact. Its three factors lie between zero and one and their deficits sum to at most (4+1/A+1/B)d≤16d. Since D<D₀≤9/2 this gives precisely 0<E=D₀−D≤324/N at all feasible sizes.

One further uniform term follows. Set c=4+1/A+1/B≤16. All three factors of f are decreasing and convex on [0,1/2], with first derivative magnitudes at most 4,6,6 and second derivatives at most 8,72,72, respectively. Consequently 0≤f''≤320 by the product rule. Since f(0)=1 and f'(0)=−c, Taylor’s theorem gives 0≤f(d)−1+cd≤160d². In particular

\[
 0\le \frac{D_0^2c}{N}-E
    \le \frac{D_0 c E}{N}+160D_0d^2
    \le \frac{37\,908}{N^2}.
\]

This is a second, fully explicit estimate, uniform even when one side stays fixed. If both sides diverge, D₀→1/2 and c→8, so NE→2 for every aspect ratio. If n≥3 stays fixed and m grows, the analogous limit is [n/(2(n−2))]²[6+2n/(n−2)].

There is also a reciprocal-side expansion. With a=1/m and b=1/n, the equation for H=D becomes 2H(1/2+abH−a)(1/2+abH−b)=(1/2−abH)². Its H derivative at (a,b,H)=(0,0,1/2) is 1/2. Substituting the Taylor polynomial and collecting through degree two gives

\[
 D=\tfrac12+a+b+2a^2+2b^2+O((a+b)^3).
\]

The coefficient of ab vanishes. These last two expansions are additional deductions from the reviewed exact equation. The source of the cubic and its factor comparison is [Wästlund’s original article](https://arxiv.org/html/2602.07563v1#S4.SS3).
