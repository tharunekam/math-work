# A dimension-independent centered elementary-symmetric bound

For every integer n≥1 and every complex vector with Σzᵢ=0 and Σ|zᵢ|²=n,

    |e_k(z)|² ≤ 2.415661 binom(n,k),     0≤k≤n.

The rational constant holds in every dimension. In particular it bounds the Gaussian remainder coefficients used for A085807. This is an auxiliary analytic lemma. The present receipt is an exact integer enclosure and the lemma's proof is on paper.

## Reduction to a scalar integral

The companion centered-esp-angular.md proves, by Cauchy's formula on the saddle circle, the logarithmic product bound and a real singular-vector projection, that for 0<k<n the left side divided by binom(n,k) is at most P A(s)², with

    s=k(n−k)/n ≥1/2,   R=√(2s),   f(t)=√(1+t) exp(−t/2),
    A(s)=sup_{0≤h≤1} (1/π)∫₀^π f(R|h+cos θ|)dθ,
    P=nⁿ/[kᵏ(n−k)^(n−k)binom(n,k)].

The ordinary two-sided Stirling factorial estimate with lower correction 0 and upper correction 1/(12m) gives P≤√(2πs)exp(1/(12s)). The orders k=0,n follow directly by the product AM–GM inequality, including n=1.

## All s≥512

If θ is uniform on [0,π] and Y=|h+cosθ|, a cosine interval of length 2y has its largest probability adjacent to an endpoint of [−1,1]. For 0<y<1 and an untruncated interval centered at a≥0, the derivative of the interval probability is the arcsine density at a+y minus its density at a−y. This is nonnegative because the density increases with absolute value. After truncation the probability decreases. Symmetry handles a≤0. Hence Pr(Y≤y)≤(2/π)arcsin√y for 0≤y≤1. The nonnegative Taylor coefficients of arcsin and their sum at 1 give for all y≥0

    Pr(Y≤y) ≤ (2/π)√y [1+y/6+3y²/40+c y³],   c=π/2−149/120.

For y≤1, bound the tail by its value at 1 times y³; for y≥1 the right side is increasing from 1. Integrate against −f'(t) at y=t/R. For j=0,1,2,3, integration by parts and t=x² give

    I_j=∫₀^∞ t^(j+1/2)(−f'(t))dt
       =(2j+1)∫₀^∞ x^(2j)√(1+x²)exp(−x²/2)dx
       ≤(2j+1)!! √[π(j+1)].

Indeed, under the normalized measure proportional to x^(2j)exp(−x²/2)dx, E[x²]=2j+1. Apply Jensen's inequality to the square root and use the elementary Gaussian moment formula. Consequently

    P A(s)² ≤ (4√π/π²) exp(1/(12s))
               [I_0+I_1/(6R)+3I_2/(40R²)+c I_3/R³]².

Every term on the right is nonincreasing in s. At s=512 the rational upper enclosure is 2.376529. This controls the complete unbounded range.

## Continuous compact range

Run `node centered-esp-uniform.js` beside the companion centered-esp-angular.js. The verifier covers [1/2,512] by 964 contiguous closed rational intervals. In each [a,b], it uses √(2πb)exp(1/(12a)) and a lower enclosure for √(2a). There are 384 angular intervals and 192 shift intervals. Their exact cosine and offset bounds give a lower bound for the distance to zero. Rounding the argument down to multiples of 1/256 and using 128 terms of the positive exponential series gives an upper bound on f. Integer square-root checks and rational upper Taylor bounds give the final prefactor. All floating-point multiplications in the angle loop are checked or bounded exact integers; a correction on each floor quotient certifies the lookup bin. The retained full-domain maximum is 2.415661, obtained on the cell with s∈[904/256,911/256] and h∈[0,1/192]. These are maximizers of the enclosure only. All dimensions follow by adjoining the analytic range above.

For comparison, Theorem 1.1 of Han and Niles-Weed, *Elementary Symmetric Polynomial Inequalities for Centered Vectors and Matrices*, gives the dimension-independent squared constant 24. Their saddle-circle argument motivates the present proof. https://arxiv.org/abs/2607.23836
