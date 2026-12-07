# A weighted extremal parameter equivalent to the diagonal Ramsey limit

Let d(n) be the minimum, over all red/blue colourings of the complete graph on n vertices, of the largest monochromatic clique order. Thus d(n)≤k if and only if n<R(k+1,k+1). The min is attained. For t≥2 define

  Q(t) = max_{2≤j≤t} log j / log d(j).

Define P(t) as the infimum of real p≥1 with the following property. For every colouring on at most t vertices and every family of nonnegative real vertex weights w_i, the largest total weight of any monochromatic clique is at least (Σ_i w_i^p)^(1/p). All logs below are natural logs. This P uses one weight and one maximum across both colours. BoundedTemplateClosure.md instead allowed separate red and blue weights and their two clique capacities.

## A uniform two-unit gap for every finite t

For every t≥2 one has Q(t)≤P(t)≤Q(t)+2. The lower bound follows from unit weights on a colouring attaining d(j) for each j≤t. The upper bound uses only the definition of the integer profile d(j).

Normalize the maximum monochromatic clique weight to one, omitting the zero-weight family. Order the weights w_1≥w_2≥⋯ and put ε=1−w_1. For j≥2 the induced colouring on the first j vertices has a monochromatic clique of order at least d(j), each of whose vertices has weight at least w_j. Hence w_j≤1/d(j). Also w_j≤ε, since every pair is a monochromatic clique. If ε=0 or there is just one vertex the conclusion is immediate.

Put q=Q(t)≥1 and p=q+2. For each integer l≥2 the number of indices j≥2 for which d(j)=l is at most the largest such j, and j≤l^q. Their combined p-th power is therefore at most min(l^q ε^(q+2),l^(−2)). The sum of l^(−2) from l=2 to infinity is at most 2/3: use

  1/l² ≤ 1/(l−1/2) − 1/(l+1/2).

If ε≥1/3 this gives Σ_i w_i^p ≤ (2/3)^3+2/3=26/27<1. When 0<ε≤1/3 let L=floor(1/ε), so L≥3. For 2≤l≤L, (l ε)^q≤l ε. Hence the part from these indices is bounded by ε³ L(L+1)/2≤ε(1+ε)/2≤2ε/3. For l>L the same telescoping comparison bounds the sum by 1/(L+1/2)≤ε/(1−ε/2)≤6ε/5. The total is ≤28ε/15≤2ε. Since 1−(1−ε)^p≥1−(1−ε)^3≥2ε for ε≤1/3, adding w_1^p completes the proof. The bound is uniform over all weights and all t. We do not assert that the additive constant two is best.

## Exact recovery of the two endpoint growth rates

The elementary Erdős first moment lower bound on R and the Erdős–Szekeres upper bound give fixed positive c,C with c log n≤d(n)≤C log n for n≥2; change constants for finite n. Write x=log t and define

  Z(t)= x/P(t) − log x,         L(t)= log(d(t)/log t).

Then liminf Z=liminf L and limsup Z=limsup L. In particular, Z converges if and only if the normalized logarithm of the diagonal Ramsey number converges. The equivalence concerns an unknown second-order asymptotic of a concrete weighted norm.

Indeed Q(t)≥x/log d(t)≫x/log x, so replacing P(t) by Q(t) changes Z by at most 2x/Q(t)^2=o(1). For each t choose j attaining Q(t) and set y=log j. Then y/x→1. To see this, y→∞ since Q(t)→∞; for any η>0, a putative subsequence with y≤(1−η)x has Q(t)=y/(log y+O(1))≤(1−η+o(1))x/log x. This contradicts Q(t)≥x/(log x+O(1)). Here u/(log u−C_0) is eventually increasing, which gives the stated uniform estimate even when y/x tends to zero.

At the maximizing index,

  x/Q(t)−log x = L(j) + (x/y−1)log d(j) − log(x/y)
                ≥ L(j) − o(1).

Also x/Q(t)−log x≤L(t), by testing the endpoint j=t in the maximum. These inequalities immediately give equality of the lower limits and the upper bound for the upper limit. To recover the other half of the upper limit, take a sequence t_h along which L is maximal asymptotically. For any fixed η>0 put t'_h=ceil(t_h^(1+η)) and choose j_h attaining Q(t'_h). Since log j_h / log t'_h→1 we have j_h≥t_h eventually. By monotonicity, d(j_h)≥d(t_h), while log j_h≤(1+η+o(1))log t_h. The preceding lower inequality gives Z(t'_h)≥L(t_h)−log(1+η)−o(1). Now send η↓0.

For clarity, the inverse relation gives the actual canonical formula. Write r_- = liminf_k R(k,k)^(1/k), r_+ = limsup_k R(k,k)^(1/k), which lie strictly between 1 and infinity by the same classical bounds. Then

  liminf Z(t) = −log(log r_+),       limsup Z(t) = −log(log r_-).

On the plateau d(t)=k one has R(k,k)≤t<R(k+1,k+1). At the two endpoints the ratios k/log t approximate the reciprocals of log R(k,k)/k and log R(k+1,k+1)/(k+1), respectively. Every sufficiently large k occurs, since R(k+1,k+1)>R(k,k): append a single vertex to an avoiding graph of order R(k,k)−1, which cannot create a monochromatic (k+1)-clique. Rounding the endpoint by one contributes o(1). Taking extrema gives the displayed identities. Consequently if Z(t) tends to z, the value in the registered Ramsey limit would be exp(exp(−z)), and conversely. No convergence of Z(t), or equality of the endpoints, is established here.

This analytic equivalence uses the actual Ramsey inverse in its definitions. It does not transfer an asymptotic from mock mass arrays, certify the value of Erdős 77, or justify a submission to the registered problem by itself.

## Exact finite plateau test

For any integer q, the condition j≤d(j)^q for every j≤t is equivalent to min(t,R(k+1,k+1)−1)≤k^q for every k. To test that k, use the largest j up to t admitting a colouring with guaranteed clique order at most k. Conversely each j belongs to the plateau ending at R(d(j)+1,d(j)+1)−1. This relation and a finite test using upper bounds for small k are in RamseyWeightPlateaux.lean.

The sample integer cutoffs use the previously checked inequality R(k,k)≤4^k. At q=6 every integer k from 2 through 8 has 4^(k+1)−1≤k^6, so the q=6 prefix condition holds through 9^6=531441 vertices. With q=8 the corresponding checks range from 2 through 14, giving 15^8=2562890625 vertices. Thus the transfer theorem gives sufficient weighted exponents 8 and 10, respectively. Finer Ramsey bounds can be substituted verbatim in the exact plateau criterion; neither sample is claimed optimal.
