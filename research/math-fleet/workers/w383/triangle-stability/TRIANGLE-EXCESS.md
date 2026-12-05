# Superlinear additive white-cell excess in the single-seed Rule 30 triangle

Let M(N) be the number of white cells in the first N closed light-cone rows of the single black seed, summing row t over −t≤z≤t. These rows contain N² cells. We obtain the unconditional conclusion

    for all K there is N₀ such that 5M(N) ≥ 2N²+KN for every N≥N₀.

This is an additive improvement over the known leading 2/5 triangle lower bound. The proof does not settle the limiting triangle density or the frequency of the central column. The published triangle bound and its sharp periodic comparison are due to the rule30-open authors. See <https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/Rule30Open/Foundations/RowWhiteDensity.md>.

## A local stability inequality for the five-phase orbit

Write w(t,z) for the white indicator, U(t,z)=∑_{i=0}^3 w(t,z+i), and P(t,z) for the [0,6]-valued three-site potential in FourFrequency.lean. The local nonnegative integer slack is

    δ(t,z) = P(t+1,z)−P(t,z)+4U(t,z)−w(t,z)−6.

It lies between zero and nine by the 32 local cases. Call a seven-bit spatial window bad when it is not one of the five rotations seen in the periodic row ...1110011100... . With earliest spatial position in the least significant bit, the five good words are 103,115,57,28,78. For a seven-bit word u at positions z−1,…,z+5, set s=u mod 64 and v=floor(u/2). There is an integer rank r on the 64 six-bit words, 0≤r≤14, with

    4·1_bad(u)+r(s) ≤ 5(δ(t,z)+δ(t+1,z))+r(v).

The attached checker calculates δ(t,z) from bits 1…5 and the next row's five sites directly from all seven bits. It checks every one of the 128 inequalities with the printed rank. The zero-sum two-row graph has 32 edges and just one cyclic component, the period-five orbit.

For a spatially and temporally translation-invariant Rule 30 distribution of white fraction p, averaging gives P(bad)≤(15/2)(5p−2). If p=2/5 then every window is good almost surely. The five good words have distinct length-six prefixes, so their overlaps force a single spatial 11100 phase on each row. The update rotates its phase by two. An invariant distribution on this orbit is uniform. Thus the uniform five-phase orbit is the unique minimizing invariant law for the joint space and time action. The same argument characterizes any finite spacetime torus attaining the minimum.

## A dyadic-period band must contain spatial defects

Use the moving coordinate j=z+t, with the leftmost black at j=0. The update is

    u(t+1,j)=u(t,j−2) XOR (u(t,j−1) OR u(t,j)).

Every fixed prefix is eventually periodic with a power-of-two period. For a direct elementary proof, suppose the lower prefix has period P=2^e after age A. The next bit, sampled P ticks apart at a fixed phase, follows an endomap of two points. Every such map is recurrent after at most one sample and has eventual period dividing two. All phases are therefore periodic with period 2P after A+P. The negative coordinates are constantly zero. Induction allows P=2^h and age 2^h for the first h nonnegative sites. Sharper established clock bounds can also be used.

Fix a moving offset R and choose a dyadic period p after stabilization of the first R+7 sites. Use the spatial window anchors R through R+2p (inclusive). For each sufficiently late t at least one of rows t and t+p has a bad window in this band. Otherwise both rows on the complete common coordinate interval [R,R+2p+6] are restrictions of five-periodic words. Their initial seven bits at R agree by the temporal period, so the two phases are identical. But the rightmost seven bits after p ticks depend only on the indicated interval at t: in the moving coordinates the backward dependence runs from j−2p to j. The moving update advances the five-phase word by one spatial site per tick. Thus the right seven bits must advance phase by p, which is nonzero modulo 5. The phases disagree, a contradiction.

Choose arbitrarily many disjoint bands by R₀=0 and R_(i+1)=R_i+2p_i+1, using p_i=2^(R_i+7) if desired. For each band take A_i beyond prefix stabilization and large enough that its anchors are in the actual cone. Pair the rows t and t+p_i for A_i≤t<N−p_i. Each occurrence of a bad window in a given row can count at most twice for that band. Let B_N count the bad windows anchored at z−1 for z∈[−t,t] in the first N rows; the moving anchors above correspond to z=−t+j+1. With C_m=∑_{i<m}(A_i+p_i), disjointness gives

    2B_N ≥ mN−C_m.

In particular B_N/N tends to positive infinity; this quantifies the number of defects per row, not their fraction among its sites. All bounds use only fixed finite bands before taking N large. There is no interchange of two unbounded limits.

## Summing over the growing triangle

For I_t=[−t,t], each spatial translate by j=0,1,2,3 adds at most j to the total white count. Thus ∑_{z∈I_t} U(t,z)≤4∑_{z∈I_t}w(t,z)+6. The sum of P(t+1,z)−P(t,z) is at most 6(2N+1) over the triangle because the intervals grow and P≥0. Consequently the sum of all δ(t,z) over its N rows is at most 15M(N)−6N²+36N+6. The δ(t+1,z) terms are bounded by the same total plus an extra final row costing at most 9(2N+1). The spatial rank difference costs at most 14 on each row. Therefore

    4B_N ≤ 30(5M(N)−2N²)+464N+105.

Combining with the disjoint bands yields 30(5M(N)−2N²)≥(2m−464)N−2C_m−105. For any K choose m=15K+233 and then N≥2C_m+105, in addition to the fixed starting ages. This proves the claimed all-N assertion.

## Direct quantitative finite instance

The first 4,096 moving bits of the actual singleton enter a cycle at age 5,393, with period 16. Each cycle row contains at least 3,895 bad seven-bit windows inside that prefix. Thus for every N≥5,393,

    30(5M(N)−2N²) ≥ 15116N−15580·5393−105.

The checker also includes much smaller witnesses (the first 160 bits settle at age 200 with period 8 and at least 146 defects per phase). Each calculation updates the exact autonomous prefix, not a cropped estimate. The finite local table and orbit are executable certificates. The elementary all-scale argument is written proof; its complete pinned Lean integration is pending.
