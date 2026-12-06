# All-order lower-band comparison for sparse long edges

Put w₁=1,w₂=2 for the natural profile and w₁=2,w₂=1 for the altered profile. At every distance d≥3 both profiles have weight d and both have zero diagonal. Write B(n,r) and A(n,r) for their respective sums of permutation products using exactly r edges of length at least three.

For every integer n≥0 and 0≤r≤max(4,⌊n/2048⌋), A(n,r)≥B(n,r). Whenever B(n,r)>0 the inequality is strict, with three exceptions: (0,0), (4,0), and (5,1). For 1≤r≤n/2048 the quantitative estimate is
$$
\frac{A(n,r)}{B(n,r)}>\frac{2^{n/84}}{4n^2}>1.
$$
Here the lower construction below gives positive sums for both profiles. This is an all-order statement about contributions to the original permanent. At a given n the whole permanent sums over all r, and the complementary values remain outside this comparison.

## Short edges and prescribed missing rows and columns

For bandwidth two, just before processing row i a four-bit mask records occupied columns i−2,…,i+1. Starting from mask 3 fills the two negative columns. To a row assign one free column with relative offsets −2,−1,1,2, whose bit labels are 0,1,3,4. Discard a transition unless bit 0 is now filled; then shift right by one bit. Ending at mask 3 requires exactly the n true columns to be filled. This handles both ends including n=0 and n=1.

Let T_k(a,b) be the transfer matrix on states with k occupied bits; a=w₁, b=w₂. An ordinary transition preserves k. Order the masks as increasing integers. For the natural profile the following vectors in increasing mask order satisfy 50 T_k v_k≤141 v_k entrywise:
- k=0: (1)
- k=1: (6,5,4,3)
- k=2: (93,114,66,74,81,47)
- k=3: (4,3,4,3)
- k=4: (1).

Rescale these five vectors by dividing them by 1,3,47,3,1 respectively. The resulting global weight v on the 16 masks lies in [1,5/2). A missing column is marked unavailable when its bit first arrives; missing columns 0 and 1 are marked in the initial mask. A missing row simply skips its assignment. Thus r missing rows and r missing columns give at most 2r exceptional transition sites, with any coincidence counted only once. A null row move has weight 1, and a full row even at an exceptional site has total outgoing weight at most 2(a+b)=6. Consequently every exceptional matrix satisfies T v≤15v, while every ordinary matrix satisfies T v≤u v with u=141/50. The final target mask is 3; its weight is 93/47, and each possible initial mask (3,7,11,15) has at most that weight. Since 15/u<6, the natural short-edge permanent of every such minor is at most u^n 6^{2r}. Individual missing rows and columns need not coincide.

For the altered profile put λ=72/25. The vector w=(142,150,49,110,52,17) at k=2 satisfies T_2 w≥λw. Four transfer steps from the terminal indicator e for mask 3 give T_2^4 e=(25,26,8,20,10,4)≥w/7. Since 142/(7λ⁴)>1/4, the altered short-edge permanent satisfies A(m,0)≥λ^m/4 for every m≥4. All transfer comparisons here involve only the stated integer matrices and vectors.

## The number of long edges can grow linearly

Choose r deleted rows, r deleted columns, and a bijection matching them with long edges. There are at most binom(n,r)^2 r! choices and each product of long weights is at most n^r. Together with the short-minor bound this yields
$$
 B(n,r)\le \binom{n}{r}^2 r! n^r u^n 6^{2r}.
$$

Suppose first r=2s is even and r≤n/2. Match the first s rows to the last s columns and the last s rows to the first s columns, with arbitrary bijections. These (s!)² assignments each have weight at least (n/2)^r when n≥6. The middle n−r sites use any altered short-edge matching. The inequality (s!)²≥r!/2^r then gives
$$
 A(n,r)\ge \frac{\lambda^n r! n^r}{4(4\lambda)^r}
$$
once n−r≥4. For odd r=2s+1, use the same endpoint crossing with s sites at each end. Reserve the first four middle sites for the cycle 0→3→2→1→0 in their local numbering. Its weight is 24 and it contributes exactly one long edge. Use any short matching on the last n−r−3 middle sites. The bound (s!)²≥r!/(r2^{r−1}) now gives a lower bound of
$$
 \frac{24}{rn\lambda^3}\frac{\lambda^n r! n^r}{(4\lambda)^r}.
$$
Here 24>λ³. Both parities therefore admit the common lower bound λ^n r! n^r/[4 n²(4λ)^r] when n≥2048, 1≤r≤n/2048.

Divide by the upper bound. We have λ/u=48/47, (48/47)^34>2, and 4λ·36<2^9. Also binom(n,r)≤(e n/r)^r: the estimate follows from r!≥(r/e)^r. The function x log(e n/x) increases on (0,n], so for r≤n/2048 the squared binomial is at most (2048e)^(2n/2048)<2^(26n/2048). Thus
$$
 \frac{A(n,r)}{B(n,r)}>
 \frac{2^{(1/34-35/2048)n}}{4n^2}>
 \frac{2^{n/84}}{4n^2}.
$$
The final quantity exceeds 1 at n=2048 and increases thereafter since the log derivative is (log 2)/84−2/n>0. This proves the quantitative theorem without a large unspecified cutoff.

## Completing up to four long edges at all dimensions

A separate exact transfer counts these coefficients for all n≤8192. It retains two recent row/column masks of ages 1,2, mature pending totals U,L, unmarked mature counts i,j, and k, the number of endpoints promoted to the mature pool. At each site open a row or close it against a recent column with weight w₁ or w₂ or a mature marked column with multiplicity L−j. Do the symmetric column operation against endpoints from previous sites. An age-two survivor matures as either unmarked or marked in one of two previous gaps and increments k. On passing the next gap, independently leave any subset of unmarked mature endpoints unmarked and mark the rest. Every long edge finally receives exactly one mark in its crossed unit gaps, giving its true length, and one increment of k. Both endpoint masks and mature counts must be empty at the terminal state, so this k is exactly the number of completed long edges. Truncating above k=4 is exact because k never decreases.

The transition graph has 350 reachable states and 3973 directed edges, including recent-mask states with partial matches. BigInt evaluation through all 8192 dimensions had no negative difference. The only ties at positive values for n≥1 were (4,0) and (5,1). The empty sectors were n=1 for r=0; n=1,2,3 for r=1,2; n≤4 for r=3; and n≤5 for r=4. The existing analytic inequality applies at every larger n for all of r=1,…,4. At r=0 the upper/lower growth bound already compares all sufficiently large n; alternatively, for every exponent n=91,…,182 the ordinary altered six-by-six transfer power is strictly larger entrywise than its natural counterpart, and all smaller degrees give the claimed scalar comparison directly. Multiplying nonnegative powers proves the strict entrywise inequality thereafter. This separate finite check uses no long-edge marked states.

For an independent test, full subset-mask DP records separate indeterminates for the two short counts. Substituting (2,1) and (1,2) and grouping by n minus their sum recovered all 130 checked weights for n≤13 and r≤4. The three programs and one complete receipt are standalone detached math-work objects:
- sector-bounds.js 3c8161bfa9286a7ebe54ffe53becda0e44fe70e0: node sector-bounds.js
- long-sector-dp.js f0430cdf4444b5b84c2083c93f37c16e64560ae0: node long-sector-dp.js 4 8192
- crosscheck-sector.js 67a33806058628806100e9e4666eab2ef62f2056: node crosscheck-sector.js
- sector-receipt.json 7244892b7f351a6822dd57065a7c39e4c7187e91.
