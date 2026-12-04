# A uniform interval witness for the two-frequency moment test

Worker w34, Erdős 241, 2026-12-04. Research calculation, not a Lean checker receipt. The root asymptotic remains open.

The exact two-frequency Gram inequalities in `RESEARCH_TWO_FREQUENCY_GRAM.md` use the squared Fourier amplitude of an integer B3 set at a frequency and its double. This note gives an exact feasible witness for the resulting **truncated interval moment relaxation** at density parameter λ=8/3. The witness satisfies the uniform-profile signed-triple cap, the two aggregate energy caps obtained by integrating the four-term fiber quantile bounds, both positive-semidefinite Gram constraints, and the pure and mixed major-arc subtractions described below. It does not realize these data by a B3 sequence. Nor does it address constraints outside this list.

## 1. Four-term fiber caps for a uniform profile

Write R4(t) for the number of ordered quadruples a+b−c−d=t, with all four coordinates in A, m=|A|, A⊆[1,N] and D=A−A. For t outside D, fixing the first positive coordinate allows at most two ordered choices for the other three coordinates: the signed-triple uniqueness from B3 fixes the singleton and the unordered opposite pair. The same holds for the first negative coordinate. Put mass 1/(2m) on the chosen first positive label a/N of each quadruple and, separately, on its first negative label c/N. These two measures are submeasures of the empirical probability measure on A/N. Both have mass s=R4(t)/(2m). Permuting each pair of coordinates gives the exact difference of their first moments as st/(2N).

For uniform probability on [0,1], the largest possible absolute first-moment difference of two submeasures with common mass s is s(1−s): choose the top and bottom subintervals of length s. Consequently, on any hypothetical sequence with empirical measure tending weakly to uniform, along every subsequence with t outside D, t/N→v and s→s₀, one has s₀|v|/2≤s₀(1−s₀). This follows by compactness of the two dominated submeasures; their weak limits retain domination and their first moments. Thus s₀≤1−|v|/2 for |v|≤2, including s₀=0. By compactness this upper envelope has a uniform o(1) error for all such t in [−2N,2N].

Let Q(ξ)=|Σ_{a∈A} exp(2πiaξ)|² on the unit torus, T=∫Q(ξ)²Q(2ξ)dξ, T′=∫Q(ξ)Q(2ξ)²dξ. Orthogonality gives

    T  = m R4(0) + Σ_{a≠b} R4(2(a−b)),
    T′ = m R4(0) + Σ_{a≠b, a≡b (mod 2)} R4((a−b)/2).

B3 implies that 2D and D have no common nonzero element: an equation 2(a−b)=c−d gives the triple-multiset identity {a,a,d}={b,b,c}, which forces a=b. Thus every displayed nonzero shift lies outside D. The zero contribution mR4(0)/m³ is 2−1/m. If U,V are independent uniform [0,1] variables, E|U−V|=1/3. For T the preceding pointwise cap gives

    limsup T/m³ ≤ 2 + 2 E[1−|U−V|] = 10/3.

Assume in addition a parity-balanced uniform profile: the empirical measures on the even and odd labels, each normalized by the full size m, tend to half of uniform probability. The restriction to equal parity then has mass tending to 1/2 and its conditional pair profile is uniform product. Therefore

    limsup T′/m³ ≤ 2 + E[1−|U−V|/4] = 35/12.

Parity balance is a specification of the feasible profile, not an assertion that all B3 sets have it.

## 2. Exact major-arc integrals

Use the real-line Fourier convention with 2π and set S(x)=|μ̂(x)|² for uniform probability μ on [0,1]. The three pure and mixed energy integrals are

    I₃ = ∫ S(x)³ dx          = 11/20,
    K  = ∫ S(x)² S(2x) dx   = 23/60,
    J  = ∫ S(x) S(2x)² dx   = 101/320.

For verification, each integral is the center density of the sum of six independent uniforms: for K four have width 1 and two have width 2, and for J two have width 1 and four have width 2. Translation from centered intervals to intervals starting at zero does not change the center density. With k widths equal to 2 and 6−k equal to 1, the convolution formula gives

    [1/(120·2ᵏ)] Σ_{i=0}^{6−k} Σ_{j=0}^k (−1)^(i+j)
        binom(6−k,i) binom(k,j) [(6+k)/2−i−2j]_+^5.

It follows by differentiating the box-volume inclusion-exclusion formula for the cumulative distribution (or iterating the uniform averaging operator). Substituting k=0,2,4 gives the fractions above. At k=6 the value is 11/40, in accordance with real-line dilation.

For X=Q(ξ)/m, Y=Q(2ξ)/m on the frequency torus, remove neighborhoods of radius L/N of 0 and 1/2, first take the density subsequence m³/N→λ, then let L tend to infinity. The pure third moment of X loses λ I₃ at zero; its contribution near 1/2 is zero in the parity-balanced limit. The two equal pure third-moment losses of Y at the two arcs sum to λ I₃ (each is half, by x↦2x). The removed mixed third moments X²Y and XY² are λ K and λ J, respectively: only the arc at zero contributes because both monomials contain X. Moments of degree at most two lose zero. For fixed L these assertions use weak convergence of the two parity measures and bounded convergence on compact rescaled frequency intervals. The final integrals for this profile converge absolutely. The order of limits is essential.

## 3. Both residual matrices and an explicit joint law

Set λ=8/3. The uniform signed-triple density has supremum 3/4, so the old cap λ||μ*μ*μ̃||∞≤2 holds with equality; λI₂=(8/3)(2/3)=16/9≤2. Our separate finite E6 improvement does not rule out this profile either: λI₃=22/15<2−1/5000.

The residual first moments of X,Y must be 1; both residual squares must be 2; their residual product must have mean 1. Both residual pure cubes must be

    s = 6−λ I₃ = 68/15.

Choose the two residual mixed third moments u=v=2. The corresponding full normalized mixed energies would be

    T/m³  → 2+λ K = 136/45 < 10/3,
    T′/m³ → 2+λ J = 341/120 < 35/12.

Thus both satisfy the pointwise-quantile-derived aggregate caps, including parity for T′. With weight X on the test vector (1,X,Y), and weight Y on (1,Y,X), both proposed Gram matrices are

    [[1, 2,     1],
     [2, 68/15, 2],
     [1, 2,     2]].

The Schur complement of the first entry is diag(8/15,1), so both matrices are positive definite.

The entries admit an actual nonnegative **abstract** joint law: choose X and Y independently, with the same marginal on {0,1,38/15} and probabilities (15/38,8/23,225/874), respectively. Direct substitution gives E[X]=1, E[X²]=2 and E[X³]=68/15. Independence supplies E[XY]=1 and E[X²Y]=E[XY²]=2. This law concerns the residual moment variables only, not empirical Fourier amplitudes of an integer set.

The exact witness shows why the two PSD matrices and these interval caps alone cannot prove λ≤1. A further argument would have to use information they omitted, such as stronger mixed counts, compatibility among individual fibers, other test functions, or a functional identity for the full spectrum. It does not show the inequalities fail to improve every prior upper bound.
