# Finite logarithmic occupation bounds at the nonproduct constant

For any finite integer B₃ set A and 1≤X<Y, put W=log(Y/X) and M=Σ_{a∈A∩[X,Y]} a^(−1/3). Let C₁=1.550186579303601839844… and d₀=1/(3 C₁^(1/3)) as in [the physical logarithmic bound](PhysicalLogOccupationBound.md). A direct finite estimate with explicit constants is

    M ≤ d₀ W + (45d₀+16)[1+log(1+W/6)/log(7/6)] + 22.                (1)

This estimate uses the positive definite kernel of that note and the finite pair-envelope counting of [PairWeightedCubicHorizon.md](PairWeightedCubicHorizon.md). It avoids stationary limits. A smooth localization improvement below gives a uniform absolute additive error at the same d₀.

## The exact finite kernel lower bound

Assign mass a^(−1/3) to log a for a∈A∩[X,Y], giving measure λ of mass M. Write I=[log X,log Y], K(s)=[2(2cosh(s/3)−1)]^(−1/2), and B=∫K=3√(6C₁). Then B²d₀³=2. Factorization in the physical note gives the exact identity

    E_K(λ)=∫K(s−t)dλ(s)dλ(t)
          =Σ_{a,b} √((a^(−1/3)+b^(−1/3))/2)/√(a+b).

For s≥0, use K(s)=e^(−s/6)/(√2 √(1−e^(−s/3)+e^(−2s/3))). Since 3/4≤1−t+t²≤1 on [0,1], K lies between e^(−s/6)/√2 and √(2/3)e^(−s/6). Thus ∫_s^∞K≤7K(s) and B≥6√2. For the test measure ν=1_I ds+7δ_left+7δ_right, one has K*ν≥B everywhere on I because the two endpoint atoms dominate both missing tails. Its quadratic energy is at most BW+28B+196K(0)≤B(W+45). Positive definiteness and Cauchy–Schwarz in the kernel pairing therefore imply

    E_K(λ) ≥ B M²/(W+45).                                              (2)

## Integer pair smoothing on a physical block

First assume Y≤X^(7/6), so W≤(log X)/6. Set h=ceil(X^(11/12)), ε=X^(−1/12), and write n for the number of vertices in the interval. Cubic packing gives n³≤18(Y−X)+6≤24Y. Put w(a,b)=√((a^(−1/3)+b^(−1/3))/2), and distribute each ordered pair's weight uniformly on [a+b,a+b+h] to form the density F. At each signed displacement the primitive quadruple contribution is ≤2M by the four coordinate-degree bounds. The squared smoothing kernel at displacement k is (h−|k|)₊/h²; these values sum to one over all integer k, since h is integral. At displacement zero every quadruple shares a coordinate by Sidon uniqueness. Across all displacements there are at most 4n³ nonprimitive quadruples (a common vertex in one of four slot pairs), each of weight ≤X^(−1/3). Thus

    ‖F‖²₂ ≤ 2M+4n³X^(−1/3)/h ≤ 2M+96ε.

Test F by s^(−1/2) on [2X,2Y+h]. The test norm squared is at most W+ε because h≤2Xε. Its inner product with F is at least E_K(λ)/√(1+ε) by monotonicity. Since εW≤1, it follows that

    E_K(λ)² ≤ (1+ε)(W+ε)(2M+96ε) ≤ (W+3)(2M+96).

Combining with (2) gives M≤d₀(W+45)+16. Indeed M/(1+48/M)^(1/3)≥M−16 by the tangent-line inequality for (1+x)^(−1/3). The empty-set case is immediate.

For a general log interval, handle its part in [0,6] by the trivial weighted bound 22 from n³≤24e⁶. Starting at log height s≥6, partition the remainder by s↦7s/6, cutting the last block at the final endpoint. There are at most 1+log(1+W/6)/log(7/6) nonempty blocks. All satisfy the moderate ratio condition, and overcounting shared endpoints only increases the upper estimate. Summing proves (1).

## Removing the remaining logarithmic error

In fact all finite B₃ rows and all physical intervals satisfy

    M ≤ d₀ W + 10¹⁰.                                                   (3)

The absolute constant is deliberately coarse. The previously explicit (1) can be much smaller at ordinary finite widths. The conclusion of (3) is bounded additive error at the sharp spectral main coefficient.

**A square partition in logarithmic height.** Write s=log a≥0, z(s)=log(1+s), and δ=1/100. For kδ≤z≤(k+1)δ set the k-th and (k+1)-st coordinates of the vector ψ(s) equal to cos(π(z−kδ)/(2δ)) and sin(π(z−kδ)/(2δ)) respectively, with other coordinates zero. Thus ψ is nonnegative, has Euclidean norm one, and has speed at most 160 in variable z. For j≥0 let Bⱼ be the enlarged physical log band |z(s)−jδ|≤2δ, s≥0. Its endpoints bⱼ,tⱼ obey bⱼ=max(0,exp((j−2)δ)−1), tⱼ=exp((j+2)δ)−1 and tⱼ−bⱼ≤0.05(1+bⱼ). Set Xⱼ=exp bⱼ, Yⱼ=exp tⱼ, εⱼ=Xⱼ^(−1/12), hⱼ=ceil(Xⱼ^(11/12)). One has Yⱼ≤2Xⱼ^(7/6), Σ εⱼ<1205, and Σ εⱼ(tⱼ−bⱼ+2)<10⁴. For the series bounds use bⱼ≥max(0,(j−2)δ), 1/(1−e^(−1/n))≤n+1, and (2.05+0.05b)e^(−b/24)<3 for b≥0.

In I∩Bⱼ use vertex envelope Hⱼ(a)=a^(−1/3)ψⱼ(log a)² and pair weight wⱼ(a,b)=√((Hⱼ(a)+Hⱼ(b))/2). Ignore pairs outside this band. Its primitive upper cost is twice Mⱼ=ΣHⱼ. The Mⱼ sum exactly to M. The previous finite smoothing argument with hⱼ yields for the pair density Fⱼ

    ‖Fⱼ‖²₂ ≤2Mⱼ+192εⱼ.

Indeed nⱼ³≤24Yⱼ≤48Xⱼ^(7/6). For bands meeting I in at least one vertex use the test gⱼ(v)=v^(−1/2)ψⱼ(log(v/2)) on [2X,4Y], zero elsewhere. All smoothed pair intervals from such bands lie inside this testing interval, since hⱼ≤2Xⱼ≤2Y. Summed squared test norms are at most W+log 2 by the square partition.

Moving a sum v=a+b to v+h′ with 0≤h′≤hⱼ changes the test lower bound by at most 162εⱼ/√v. In fact the log argument moves at most εⱼ, ψⱼ has Lipschitz constant at most 160 in physical log coordinates, and the multiplicative square-root loss is at most εⱼ/2. Every log unit interval has λ-mass ≤5, since its vertex count has cube ≤24e^(s+1) and its weights are ≤e^(−s/3). Thus ∫K(s−t)dλ(t)≤75 for every s by the exponential upper bound on K and a geometric series. In particular E_K(λ|Bⱼ)≤375(tⱼ−bⱼ+2). The total loss replacing the smoothed tests by their values at the exact pair sums is <162·375·10⁴.

**Restoring cross-band interactions.** For a pair with physical logs s,t put v=(a+b), c=log(v/2), so c lies between s,t. For |z(s)−z(t)|≤δ, any nonzero ψⱼ(s) or ψⱼ(t) ensures that both vertices lie in Bⱼ. Writing θ=a^(−1/3)/(a^(−1/3)+b^(−1/3)), one has wⱼ(a,b)/w(a,b)≥θψⱼ(s)+(1−θ)ψⱼ(t) by quadratic-mean domination. The sum against ψⱼ(c) over j is therefore at least 1 minus

    20000 (s−t)² / (1+min(s,t))².

Indeed 1−⟨ψ(s),ψ(c)⟩=‖ψ(s)−ψ(c)‖²/2, and z is 1/(1+min(s,t))-Lipschitz on this interval. The same lower bound applies when |z(s)−z(t)|>δ, because the stated error is then at least one and all terms are nonnegative.

The kernel-weighted integral of the squared quotient above is less than 137200. To see this, partition s,t into unit cells with indices i≤j and double. Each pair of cells has product mass at most 25. The weight K(s−t) is at most exp(−max(0,j−i−1)/6). The sum of (i+1)⁻² is less than two, and the l=j−i sum of (l+1)² exp(−max(0,l−1)/6) is at most 4·7³=1372 by the geometric-series derivative and 1−e^(−1/6)≥1/7. Combining this with the smoothing loss and rounding upward gives

    E_K(λ) ≤ 4·10⁹ + Σⱼ ∫Fⱼ gⱼ
           ≤ 4·10⁹ + √[(2M+4·10⁹)(W+1)].

There are finitely many relevant bands for finite X,Y. The square-root bound is Cauchy over both j and the physical variable. With C=4·10⁹ the last expression is ≤√[(2M+2C)(W+1+C)] by two-vector Cauchy. Use (2), take cube roots, and use M/(1+C/M)^(1/3)≥M−C/3. One obtains M≤d₀(W+1+C)+C/3≤d₀W+10¹⁰, since C+1>45 and d₀<1. This proves (3).

## Consequences for finite rank windows

For any interval of ranks M₀≤i≤N in an arbitrary finite or infinite B₃ row,

    Σ_{M₀≤i≤N, aᵢ>0} aᵢ^(−1/3) ≤ C₁^(−1/3) log(N/M₀) + 10¹⁰+3.

Cubic packing gives aᵢ≥i³/36 for every i with aᵢ>0 (the first two ranks follow directly). The terms with aᵢ≤N³ lie in [max(1,M₀³/36),N³], of log width at most 3log(N/M₀)+log36. Every remaining term is less than 1/N, for a total at most one. Apply (3) and note d₀log36<2. Replacing 10¹⁰ by the explicit logarithmic error (1) gives an often much smaller all-finite bound.

Since aᵢ^(−1/3)=pᵢ^(−1/3)/i, this controls the power mean of order −1/3 on every finite rank window. Ordinary weighted convexity also gives an arithmetic-price lower bound C₁ log(N/M₀)−O(1) for Σpᵢ/i, with an absolute finite error. For example, omit any zero price and let H=Σ1/i on the remaining interval. Jensen gives Σpᵢ/i≥H⁴/(Σaᵢ^(−1/3))³. Here H=log(N/M₀)+O(1) uniformly, which proves the assertion. The separately established strict, noneffective improvement at asymptotically diverging width still applies.
