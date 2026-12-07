# A lower bound for the proportion of cubic violations in moving intervals

Let a(1)<a(2)<… be a B₃ sequence of nonnegative integers and C=(4/3)(∫₀¹(1−x²+x⁴)^(−1/2)dx)²=1.5501865793…. For 0<c<C put δ(c)=1−(c/C)^(1/3). At c=1 the number is 0.13595039544….

**Anchored moving intervals.** For every δ<δ(c) there are positive constants L and m₀ such that for every m≥m₀ at least one x with m≤x≤Lm satisfies
\[
    \#\{j:m<j≤m+x,\ a(j)>c j³\} ≥ δx .
\]
Both constants are uniform over the choice of sequence. In particular the upper natural density of the ranks with a(j)>c j³ is at least δ(c). Each sufficiently wide multiplicative window of prefix lengths has an endpoint with bad proportion at least any fixed δ<δ(c). If natural density exists, it is at least δ(c).

## Proof by passing to the complementary subsequence

It suffices to take 0<δ<δ(c). Write λ=1−δ, so c/λ³<C. Choose P with max(1,c/λ³)<P<C. The pair-weighted shell theorem in `PairWeightedCubicHorizon.md` gives an integer B≥2 and M₀ such that every finite B₃ row of sufficient length has at least one violation b(k)>Pk³ on [M,BM] whenever M≥M₀.

Choose an integer H≥2 with c(1/λ+2/H)³<P. Fix m≥max(1,M₀), set M=Hm, and take x(k)=ceil(k/λ) for M≤k≤BM. All these lengths lie between m and Lm for any integer L≥BH/λ+1. Suppose all tested lengths contain fewer than δx(k) bad ranks in (m,m+x(k)]. They then contain more than λx(k)≥k good ranks. List the good absolute ranks in increasing order, m<j₁<j₂<…. At least BM are available, and jₖ≤m+x(k) throughout the shell. The row b(k)=a(jₖ) inherits B₃. At every tested rank,
\[
 b(k)≤c jₖ³≤c(m+k/λ+1)³≤c(1/λ+2/H)³ k³<Pk³ ,
\]
contradicting the finite shell theorem for b. This proves the anchored assertion.

For the moving-prefix assertion, use good ranks from the beginning of the sequence and set M=n. If every tested endpoint x(k)=ceil(k/λ), n≤k≤Bn, has fewer than δx(k) bad ranks, the kth good index satisfies jₖ≤x(k). For all sufficiently large n this again gives b(k)<Pk³. Every tested prefix length lies between n and (B/λ+1)n. Taking δ increasingly close to δ(c) proves the upper natural density claim.

There is additional persistence for the cumulative proportions. Choose δ<δ'<δ(c). If an endpoint x contains at least a fraction δ' of bad ranks, every larger endpoint y≤(δ'/δ)x contains at least a fraction δ because the count is nondecreasing. Using the moving-prefix assertion at the base kn with k(δ'/δ−1)≥1 produces n+1 consecutive prefix lengths with proportion at least δ inside (n,L'n] for a uniform L'. This last conclusion concerns prefix proportions; the separate `RelativePriceBlocks.md` proves consecutive violations by individual ranks.

## An explicit bound at the unit cubic

Take δ=27/200=0.135, λ=173/200, P=31/20, B=2^100000 and H=2048. The concrete analytic shell bound at P is derived in `RelativePriceBlocks.md`. In the argument above the rational arithmetic is exact:
\[
  20(200·2048+346)^3 < 31(173·2048)^3 ,
\]
with integer difference 888333612029664. Also (200·2048/173+1<2369). Thus for every m≥512·2^100000 some x with 2048m≤x≤2369·2^100000m has at least 27x/200 unit-cubic violations in (m,m+x]. The statements here are mathematical consequences of the weighted finite shell estimate. The numerical RMS lower scalar is separately kernel checked.

The proportion can be much larger for an individual sequence. The bound supplies upper-density and recurring moving-interval estimates, without an assertion of lower natural density 0.13595.
