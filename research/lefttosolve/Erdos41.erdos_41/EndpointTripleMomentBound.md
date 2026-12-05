# A pointwise bound on the proportion of represented triple sums

For nonnegative integer B₃ sets A, uniformly over choices of A which may change with the height N,

    limsup_(N→∞) |(A+A+A)∩[0,N]|/N ≤ 0.280123409.

The exact upper bound given by the argument is

    (1/6) max_(0≤z≤4) { z(1−z/9)/2
                + √[(2z−z²/2)(1/2−z/18−z²/162)] }.                  (1)

It is about 0.28012340817244. This single-endpoint estimate uses signed-triple uniqueness, both sum and difference pair densities, their common Fourier energy, the full pair mass, and the first absolute difference moment. It applies even when the integer sets are finite. A complementary bound of 0.117744 holds for moving logarithmic averages in [LogarithmicPairTripleDensity.md](LogarithmicPairTripleDensity.md). Earlier endpoint estimates and the underlying limiting pair norm argument appear in [TransportTripleDensityBound.md](TransportTripleDensityBound.md).

## Pair measures at one endpoint

Replace A by A∩[0,N]. Compactness permits passage along any chosen sequence of endpoints to a weak limit μ of N^(−1/3)Σ_(a∈A)δ_(a/N) supported on [0,1]. Triple counting on each subinterval gives uniformly bounded mass and no atoms in the limit. Write m=μ([0,1]) and suppose m>0. Let X,Y,Z be independent with common probability law μ/m. The ordinary signed-triple bound gives μ*μ*μ̃≤2 dx, where μ̃(E)=μ(−E). Indeed fixing a noncancelled signed integer difference a+b−c allows at most two ordered triples. The cancelling cases are only O(|A|²), negligible after scaling by N. Portmanteau on bounded open intervals gives the limiting bound.

Convolving with μ̃ yields μ*μ*μ̃*μ̃≤2m dx. The density g of X+Y on [0,2] consequently has squared L² norm ≤2/m³: mollify the probability pair measure by a smooth approximate identity, express its squared L² norm as the integral of the fourfold difference measure against the nonnegative autocorrelation of the mollifier, then take the weak L² limit. The same reasoning for X−Y gives the identical bound since its autocorrelation is the very same fourfold measure. Set z=m³. Since g has mass 1 on an interval of length 2, this already gives z≤4.

## Two lower moment bounds from the same energy

For every nonnegative probability density h supported on [0,∞) with finite first moment b>0,

    ‖h‖₂² ≥ 4/(9b).                                                   (2)

Indeed test h against (1−t/(3b))₊, whose squared L² norm is b. Its h-integral is at least 1−b/(3b)=2/3. The case of infinite b is unnecessary here.

Put u=E X and v=E|X−Y|. Applying (2) to g with b=2u gives u≥z/9. The density of |X−Y| on the positive half-line has squared norm twice that of the symmetric density of X−Y, and hence at most 4/z. A second application of (2) gives v≥z/9. There is no atom at zero because the difference measure is absolutely continuous.

## Centering the convolution test

Define F(s)=P(Z≤1−s) on 0≤s≤1 and F=0 on 1<s≤2. Then

    ∫₀² F(s) ds = 1−u,      ∫₀² F(s)² ds = 1−u−v/2.

The second integral equals 1−E max(X,Y), using max(X,Y)=(X+Y+|X−Y|)/2. After projecting both g and F onto the constants in L²[0,2], Cauchy–Schwarz gives

    z P(X+Y+Z≤1)
      ≤ z(1−u)/2
        + √[(2z−z²/2)(1/2−u²/2−v/2)].

The right side decreases in u and v. Insert the two lower moment bounds. If m=0 the limiting triple count vanishes. Otherwise the sum of three vertices has an absolutely continuous law, so the boundary at 1 causes no ambiguity. All but O(|A|²) ordered representations use three distinct vertices; the B₃ hypothesis gives exactly six for each such actual sum. Dividing the ordered limiting mass by six proves (1).

## Exact arithmetic check

For any t exceeding z(1−z/9)/2 on 0≤z≤4, the bracket in (1) is at most t exactly when

    324t² −324(t+1)z +(36t+198)z²−23z³ ≥ 0.

Take t=6·280123409/10⁹. The required preliminary strict inequality follows from z(1−z/9)/2≤10/9 on this range. The accompanying cubic Bernstein calculation uses rational integer endpoints. Positivity of all four Bernstein coefficients on every closed subinterval proves strict positivity throughout, including the maximizer. The reciprocal computation uses the exact candidate z=2543046/10⁶ and the same polynomial with t=6·280123408/10⁹ to enclose the maximum between the two decimal rationals.

The proof uses mathematical measure theory plus a native exact integer certificate of the last scalar maximization. The root question of unbounded cubic prices remains open here.
