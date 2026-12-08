# Product-chain anti-concentration for native grids (w48)

Written theorem, not an original-root proof or a pinned Lean receipt. This complements NativeGridDeficitDistribution.md: it does not assume that lines nearly exhaust the old-site pool. Unlike the preceding low-dimensional deficit bounds it applies to arbitrarily many axes, as well as simultaneous different signed linear tests. The underlying product-of-chains argument is classical; the application below is to actual B3 driver labels.

## 1. Exact interval comparison for arbitrary distinct integer lists

Let S_i be a set of K_i distinct integers, each chosen uniformly and independently, i=1,...,m. Put R=sum_i(K_i-1), P=product_i K_i, and
    c_j=[z^j] product_i (1+z+...+z^(K_i-1)).
For integer W>=0 let w=min(W+1,R+1) and define
    C(K,W)=sum_{j=b}^{b+w-1} c_j, b=floor((R+1-w)/2).
Then for every real interval J of width W,
    number of tuples with sum in J <= C(K,W).
The same bound applies to any real width W>=0 after replacing W by floor(W). In particular it bounds the probability by C(K,W)/P, irrespective of translations, signs or physical magnitudes of the individual lists. It is attained as an abstract list bound by consecutive integer lists and a central integer interval.

Proof: index each list increasingly by 0,...,K_i-1. The product of the index chains admits a decomposition into saturated symmetric chains, each with consecutive ranks l,...,R-l. Here is a direct construction, without a Sperner theorem hypothesis: for a rectangle [0,a]x[0,b] with a<=b take the bottom row (0,0),...,(0,b) followed by (1,b),...,(a,b). Remove it; the remaining rectangle [1,a]x[0,b-1] is a translated rectangle with total rank range [1,a+b-1]. Repeat. For a>b interchange the coordinates. This partitions the rectangle into saturated symmetric chains. Inductively multiply the chains of a product by the next index chain and use this rectangle construction; the original symmetric rank offsets make the resulting chains symmetric in the full product. Along each chain, the actual sum of the lists increases by at least one per step. Hence the number of hits in J is at most min(chain length,w). The central rank band of w consecutive ranks intersects every symmetric chain in exactly that many ranks (either choice of the middle band when parity differs works). Summing establishes the exact comparison.

For an explicit scale bound let
    V=sum_i(K_i^2-1),  V>0.
Then
    C(K,W)/P <= min(1,89*(floor(W)+1)/sqrt(V)).
Proof: the distribution c_j/P of the sum of independent consecutive uniform indices has variance V/12 and a log-concave pmf. For completeness each uniform pmf is log-concave with interval support. A nonnegative log-concave interval-supported pmf p has all 2x2 minors nonnegative in its Toeplitz array (p[j-i]); this follows by comparing the products at the two middle indices with those at the two outer indices of equal total index, using the decreasing consecutive ratios on the support. If the outer product is positive the middle indices are in the support, and otherwise the claim is automatic. Convolution corresponds to Toeplitz matrix multiplication, and the two-row Cauchy-Binet expansion gives nonnegative minors for the product (all relevant sums are finite). In particular adjacent minors give log-concavity of the convolution, with interval support. Let M be its peak, attained at j0, and t=ceil(2/M)<=3/M. On each side of the mode, the value at distance t is <=M/2: otherwise monotonicity would give more than unit total mass over the mode and those t successive indices. Concavity of log p (or the decreasing-ratio argument, with zero values handled by interval support) implies p[j0+jt],p[j0-jt]<=M*2^(-j) for every integer j>=0. Monotonicity between these indices bounds the second moment about j0 by
    2 M t^3 sum_{j>=0}(j+1)^2 2^(-j) = 24 M t^3 <=648/M^2.
Variance is no larger. Thus M<=sqrt(7776)/sqrt(V)<89/sqrt(V). Summing the central w entries proves the bound. When V=0 use probability at most one.

## 2. True B3 groups and growing dimension

Let X_1,...,X_d be disjoint finite nonempty subsets of a genuine integer B3 set, with k_i=|X_i|, and let delta_i be arbitrary prescribed signs. Form any partition of selected axes into disjoint groups of sizes 1,2,3. For each group G,
    S_G={sum_{i in G} delta_i x_i : x_i in X_i}, K_G=product_{i in G} k_i.
These labels are distinct. Indeed equality moves negative terms across, producing two equal ordinary |G|-term sums; pad with an identical site to length three. Equality of the resulting multisets and disjoint role sets give equality in every coordinate. Uniform independent axis choices therefore give independent uniform labels in these groups. Condition on all unselected axes: their contributions are translations. Consequently
    Prob(sum_i delta_i x_i in J) <= C((K_G)_G,W)/product_G K_G
for every such partition, and the infimum of these bounds is valid.

For any collection of old words whose possible signed sums lie in an interval of width W (for example three fixed role pools with diameters L_1,L_2,L_3 give W=L_1+L_2+L_3), occupancy of a native driver grid at a fixed total T implies the signed driver sum lies in a translate of that interval. Arbitrary adaptive deletion of cells can only decrease its occupied fraction. The bound applies without requiring disjointness of old words along lines or near-saturation of the old pools.

In particular, if every axis has >=k sites, take floor(d/3) disjoint triple groups. For k>=2 the occupied fraction is at most
    min(1, 89*(floor(W)+1)/sqrt(floor(d/3)*(k^6-1))).
If the old-pool diameter bound is W<=D*m^3 and k>=eta*m, this is O(D*eta^(-3)/sqrt(d)), even with arbitrary external driver heights. More generally a positive density of occupied cells forces the number of grouped driver axes at the old-pool critical size to be bounded independently of the physical scale. It also forces sum_G (product_{i in G} k_i)^2-1 (summed groupwise) to be O((W+1)^2) for every partition. This gives a different obstruction from the previous linear-arity near-saturation theorem, in the regime of many independent axes.

The same conclusions hold with independent nonuniform finite axis laws each bounded pointwise by 1/k_i, where k_i is any positive integer: each such law is a convex combination of uniform laws on k_i-element subsets of its support. To see this, the extreme points of the finite simplex cut out by these coordinate caps must have every coordinate either zero or 1/k_i: two fractional coordinates allow opposite perturbations, while one fractional coordinate contradicts the sum constraint. Apply the uniform result to each mixture component.

## 3. Simultaneous signed tests of genuinely independent types

Consider r simultaneous driver constraints
    sum_i v_i x_i in J_1 x ... x J_r,
where each v_i is a fixed integer column of length r, and J_l is a real interval of width W_l. Assume there are r linearly independent column types v^(1),...,v^(r). Choose disjoint collections I_b of axes of type v^(b) (axes outside the collections can be arbitrarily conditioned on). Let B be the invertible matrix with these types as columns. After conditioning, the independent scalar variables T_b=sum_{i in I_b} x_i must each belong to an interval of width
    W'_b=sum_l |(B^(-1))[b,l]| W_l.
Within each I_b group axes into blocks of at most three as in section 2. Independence across the collections gives the product upper bound
    Prob(all r tests) <= product_b C((K_G)_{G subset I_b},floor(W'_b))/product_{G subset I_b} K_G.
One may take any grouping separately in each collection. A translated or reflected type can also be dealt with by incorporating the reflection into the corresponding scalar variable. The proof does not assume that actual occupancy decisions across the different old cohorts are independent; the necessary interval events alone give the bound.

For example, if the two tests are U+V and U-V with widths W_+,W_-, then U,V independently lie in intervals of widths (W_++W_-)/2. This imposes two independent product-chain penalties, not just one. For r growing, if each of r independent types has enough grouped critical axes to make its individual probability bound <=theta<1 after inverse-matrix widening, simultaneous occupancy is at most theta^r. This holds for arbitrarily adaptive omissions.

## 4. Scope and exact finite checks

The exact product-chain bound is sharp for arbitrary integer lists (unit-spaced lists). This is not an assertion that genuine B3 triple-label lists attain that extremal configuration. The quantitative bound and independent-type extension are written mathematics. The separate checker verify_native_grid_anticoncentration.js verifies exact central coefficient comparisons, equality on consecutive lists, distinct signed block labels in actual finite moment-curve integer B3 donors, and the two-type U+V,U-V product bound. The general log-concavity estimate and arbitrary-r proof are not established by those finite tests; no pinned Lean verdict.

The actual obstruction to applying this result to the unrestricted Erdős 41 root is that the current lower extraction (NativeCentreRectangles and the coherent hypermatching theorem) provides low-arity rectangles and many earlier cohorts with a shared shift; it does NOT guarantee many independent critical-size axes or many linearly independent column types with dense simultaneous occupancy. No contradiction is claimed from the number of cohorts alone. The next step would need to force independent signed tests, or supply a different all-scale mechanism, on the same actual bounded-cubic parent.
