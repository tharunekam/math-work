# The stationary barrier at the exact dimension 2/3

The stationary shell model of StationarySingularCubicMeasure.md can be realized on a set of Hausdorff dimension **exactly 2/3**. At that dimension it retains positive cubic lower mass at every radius, bounded global signed triple densities, and finite critical shell energy. This is the endpoint forced by the stationary necessary condition for a hypothetical counterexample. The construction here supplies the logarithmic Fourier estimate directly.

## A random tree at the endpoint

Use Q=4096. At level n have P_n surviving intervals of length Q^{-n}, with P_0=1. At every parent choose, independently and uniformly, one residue class of child indices, modulo 16 at ordinary levels or modulo 8 at wider levels. These choices retain respectively 256 or 512 children from each parent. Set

    b(n)=floor(17 log₂(1+n/100)).
    
The increments of b(n) lie in {0,1}, as the unrounded increments are less than one. Make level n wider precisely when b(n)>b(n−1). Then

    P_n = 256^n 2^{b(n)} ≍ Q^{2n/3}(1+n)^{17}.

Put equal mass on surviving children at every step, producing the probability τ. Its compact support K has dimension at most 2/3 from the displayed covers. For any interval of length between Q^{-n-1} and Q^{-n}, at most three level-n intervals meet it (including boundary cases). Its mass is at most 3/P_n. Thus for 0<r≤1/2 the mass on any interval of length r is at most C r^{2/3}(1+log(1/r))^{-17}. This proves dimension at least 2/3 for any positive-mass restriction. It also gives finite 2/3-Riesz energy by integration in r. The deterministic sibling-gap estimate from the previous paper still holds: each pair of siblings differs in its child labels by at least 8 and at most Q−8. The allowed positive difference bands are [7,Q−7]Q^{-l}.

## Fourier proof with logarithmic improvement

Let τ_n be uniform Lebesgue mass on the retained level-n intervals, each of mass 1/P_n. These converge weakly to τ. Put e(x)=exp(−2πix). Conditional on the first n levels, write A_n for the surviving parent indices and X_u for the retained child labels of u∈A_n. Each child set has fixed size L, either 256 or 512. A direct integration over subintervals gives at every integer m

    τ̂_{n+1}(m)−τ̂_n(m) =
      h(m/Q^{n+1}) P_n^{-1} Σ_{u∈A_n} e(mu/Q^n) Z_u(m),
    Z_u(m) = L^{-1} Σ_{v∈X_u} e(mv/Q^{n+1}) − Q^{-1} Σ_{v=0}^{Q−1} e(mv/Q^{n+1}),
    h(s)=∫₀¹ e(sx) dx.

The centered complex variables Z_u are independent conditionally, have modulus ≤2, and mean zero because every child index has the same inclusion probability L/Q. The sum apart from h is periodic in m modulo Q^{n+1}. Hoeffding's inequality on real and imaginary parts followed by the union bound over these Q^{n+1} residues gives, except on events of summable probabilities, a bound B√((n+1)/P_n) for its modulus uniformly in m. Indeed choose constant B large enough that 4 Q^{n+1} exp(−c B²(n+1)) is summable. By Borel–Cantelli a single random constant covers the finitely many initial exceptions. Since |h(s)|≤min(1,1/(π|s|)), this yields

    |τ̂_{n+1}(m)−τ̂_n(m)| ≤ C Q^{-n/3}(1+n)^{-8} min(1,Q^{n+1}/|m|).

For m≠0 the initial uniform measure has coefficient zero. Summing from n at least floor(log_Q|m|) is bounded by its first geometric-scale term. Below that index the additional factor Q^{n+1}/|m| makes the sum geometrically largest at its upper end. In detail, Σ_{n<H} Q^{2n/3}(1+n)^{-8} ≤ C Q^{2H/3}(1+H)^{-8}, by splitting at H/2. The weak limit therefore has

    |τ̂(m)| ≤ C (1+|m|)^{-1/3} (1+log(2+|m|))^{-8}.

Perform the smooth interior restriction and translation by 3 from the preceding paper to obtain a probability ν on F⊂[3,4]. The bound holds for all real frequencies: in the Fourier-series convolution split the summation into the region where |m−k|≥|m|/2 and its complement and use uniform rapid coefficient decay on the complement. The weight with the logarithm is comparable at constant multiples of its argument.

## Summing scales at the endpoint

Set μ=Σ_R R^{1/3}(x↦Rx)_#ν as before, for R=Q^j. In particular every signed three-shell output from scales R≥b≥a satisfies 2a≤|t|≤12R. Write d=log_Q(R/a) and e=log_Q(b/a). Put W(y)=1+log(2+y). Fourier inversion and the new decay control the density of this weighted three-shell convolution by a constant times

    ∫₀^∞ y^{-2/3}(1+y)^{-1/3} W(Q^d y)^{-8} W(Q^e y)^{-8} W(y)^{-8} dy.

This follows by putting y=a|ξ| and bounding the first two power factors by (R|ξ|)^{-1/3} and (b|ξ|)^{-1/3}; the scaling powers cancel exactly. At 0<y<Q^{-d/2} the integral is O(Q^{-d/6}). At larger y the first logarithmic factor is O((1+d)^{-8}). The integral of the remaining envelope is finite, since it is O(y^{-1}W(y)^{-8}) at infinity. The resulting bound is O((1+d)^{-8}), uniformly in e and in the absolute scales.

For fixed t≠0 there are at most d+2 possible absolute scales per ordered pair d,e. Summing is legitimate because Σ_{d≥0}(d+1)(d+2)(1+d)^{-8} is finite. For a designated input in a fixed positive compact shell, the absolute scale is fixed up to bounded multiplicity for each d,e. Integrating 1/|t| over 2a≤|t|≤1 costs O(1+d). The same series gives finite shell energy. The conclusions on interval mass, cubic lower growth, constant rescaling to meet exact triple caps, and stationary random phase are now exactly as in the earlier model.

The support is contained in the union of the origin and countably many dilates of a set of dimension 2/3. Each nonzero shell measure has dimension 2/3 by the interval estimate. Thus the dimension assertion is exact. No arithmetic discretization or solution of the integer problem follows from the measure.

## Why the dimension is forced in the stationary limit

In the genuine stationary tangent argument, finite critical energy for mixed output x+y−z with y in a fixed positive shell and µ([0,r])≥c r^{1/3} forces finite endpoint 2/3-Riesz energy of the shell restriction. For y,z in the shell with δ=|y−z|≤1/2, restrict x to [0,δ]. The output has absolute value at most 2δ. Integrating the kernel gives at least (2δ)^{-1} μ([0,δ])≥(c/2) δ^{-2/3} for this pair. The diagonal has zero product mass because the cubic interval estimate excludes atoms. The contribution of larger separations is finite by compactness. In particular the measure charges no set of dimension less than 2/3 there; our example realizes that exact dimension and still has all the stated critical boundedness properties.

The martingale Fourier estimate uses the method of P. Shmerkin, *Salem sets with no arithmetic progressions*, Theorem 2.1; its additional logarithmic estimate for the present choices is derived above. https://arxiv.org/pdf/1510.07596
