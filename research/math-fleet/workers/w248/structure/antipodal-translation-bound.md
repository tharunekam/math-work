# The antipodal translation has distance at least twice the norm scale at every level

Let n>2, Q=SL₂(ℤ/n)/{±I}, α=((3+√13)/2)^(1/4), k=⌊n/2⌋ and t the class of T. Both signed lifts of t^k and t^k itself have distance at least

    min{(n−1)/2, log_α((n²−8)/10)−1}.

In particular liminf diam(SL₂(ℤ/n))/log n ≥ 2/log α = 6.695887... . This is uniform in n and identifies a specific point in each quotient. The proof below also places a polynomial number of distinct points in each sufficiently deep cumulative tail. Distances and generators are the registered ones. This result does not assert consecutive-layer unimodality.

## A single reduction covering odd and even n

Work on the upper half-plane, with base point i. For odd n let M=T^(−1/2)=[[1,−1/2],[0,1]], and for even n let M=I. If an integral matrix W reduces projectively to t^k, choose its sign so it reduces to T^k. Put K=W M⁻¹. Then K=I+(n/2)X with X integral. In the odd case 2K is integral, and reduction modulo odd n gives 2K≡2I since 2k≡−1. In the even case the assertion follows directly from W≡T^(n/2) mod n. Also K≠I. Equality would make an integral matrix equal to T^(−1/2) in the odd case, or make T^(n/2) trivial in the even case.

For det X≠0 the determinant identity gives tr K=2−(n²/4)det X, hence |tr K|≥n²/4−2. On the other hand |tr(W M⁻¹)|≤(5/2)||W||₂, by expanding the trace and bounding each entry by the operator norm. A representative of word length L has ||W||₂≤α^(L+1), by the sharp translation-block norm estimate in W03. This gives the logarithmic alternative.

For det X=0 we have tr X=0, X≠0, and X²=0. Choose an oriented integral basis beginning with a primitive vector spanning the rational kernel. Its change-of-basis matrix A belongs to SL₂(ℤ) and A⁻¹XA=mE₁₂ for a nonzero integer m. Thus A⁻¹W i=T^(nm/2)A⁻¹M i. Each step of a length-L integral spelling of W changes the real part of its prefix orbit at i, viewed after A⁻¹, by at most one. Indeed, S and S⁻¹ fix i, and for every integral unimodular P, |P(i±1)−P(i)|=1/(|c(i±1)+d| |ci+d|)≤1, where (c,d) is its bottom row. Multiplying W by a central sign does not affect this action. Likewise |A⁻¹M i−A⁻¹i|≤1/2, since |c(i−1/2)+d|≥1 for integral (c,d) with gcd one. The two endpoints therefore differ in real part by at least (n−1)/2. This proves the linear alternative even though M need not be integral.

## Many points in the tail

For any B∈SL₂(ℤ), fix a spelling of projective length r and put H_B=||B||₂. Every registered projective word of length L representing t^k times the residue of B satisfies

    L ≥ min{(n−1)/2−r, log_α((n²−8)/(10 H_B))−1}.

Apply the previous dichotomy to W B⁻¹. For the parabolic alternative the displayed spelling of W B⁻¹ has length at most L+r. For the trace alternative bound ||W B⁻¹||₂≤||W||₂ H_B, using the reciprocal singular values of determinant-one B. The same result holds for each signed lift by projection.

For an integer H≥1 with 2H<n, construct one positive integral B for each coprime pair (a,c) in [1,H]². Start with column (a,c), repeatedly subtract the smaller coordinate from the larger, using (1,1)→(1,0) at the last step. Reverse these steps with the two elementary positive shears R=T and L=ST⁻¹S⁻¹. Applied to I the result has first column (a,c); after the first shear its second column is componentwise at most its first, and this inequality persists. Thus ||B||₂≤2H and r≤3(a+c−1)≤6H. The columns are projectively distinct modulo n since their entries lie in [1,H] with 2H<n. At least H²/4 of the pairs are coprime: the number excluded is at most H² times Σ_{j≥2} j⁻² ≤ 3H²/4 by bounding the terms after j=2 by an integral. Consequently at least H²/4 projective elements, and at least H²/2 signed elements, have distance at least

    min{(n−1)/2−6H, log_α((n²−8)/(20H))−1}.

In particular for every fixed 1/log α<c<2/log α, writing d=⌊c log n⌋, the original signed group has at least C(c) n^(4−2c log α) elements of distance ≥d for all sufficiently large n. Take H=⌊n^(2−c log α)/(40α)⌋. This gives a lower bound on the total population from d to the diameter. It alone does not control differences of adjacent sphere sizes.

The underlying integral trace obstruction and sharp norm constant appear in the earlier W03 layers note. The bounded-denominator rational target, its parabolic displacement estimate, the all-level antipodal lower bound, and the explicit tail population estimate are the advances here. This is a mathematical proof. Native Lean component verification is recorded separately.

## Pointwise late-sphere lower bound by uniform expansion

The same polynomial lower bound holds on each individual sphere when

    4/(2 log α + log φ) < c < 2/log α,

where φ=(1+√5)/2. Let U_d denote the complement of the closed radius-d ball in the original signed Cayley graph. The radius-d sphere contains the external vertex boundaries of both U_d and B_{d−1}. These sets are disjoint, so at least one has size at most half the group. The known uniform vertex expansion for the congruence family with these fixed generators therefore gives g_n(d)≥h min(|B_{d−1}|,|U_d|) with a constant h>0 independent of n. For U_d use the preceding construction at d+1, absorbing the one-step change in H into its constant. For the ball side, the proven positive-density integral growth through every radius c₀ log n with c₀≤5.3374 gives |B_{d−1}|≫n^(min(c,5.3374) log φ). In the displayed range this exponent exceeds 4−2c log α. We obtain

    g_n(⌊c log n⌋) ≫_c n^(4−2c log α)

for every sufficiently large n. The expansion input is the fixed-generator congruence property τ used in the earlier strided-unimodality proof. Only this individual-sphere corollary uses expansion; the explicit antipode and the cumulative counting theorem are elementary.
