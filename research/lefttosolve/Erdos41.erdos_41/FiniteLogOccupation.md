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
