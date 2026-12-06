# Two additional comparisons for the two innermost bands

Use the four-bit short transfer and its verified constants u=141/50, λ=72/25 from 77178db4b16e5a65544bd9a8d616a2a82712213c. Let P and Q be the short-only matrices with weights (2,1) and (1,2) on distances one and two respectively.

**Whole-matrix robustness.** For every n≥5 and every nonnegative, possibly nonsymmetric matrix E supported on distances ≥3 whose entries have total sum ≤n/3600, per(P)>per(Q+E). In particular an identical E added to both matrices preserves the strict comparison for these dimensions.

Put s_i=Σ_j E_ij. For a fixed subset S of r rows, the sum of products over all choices of distinct long columns is at most ∏_{i∈S}s_i by dropping the distinctness requirement. Each remaining natural short-edge minor has permanent ≤u^n 36^r as in the cited transfer proof. Summing over the nonempty subsets and applying AM–GM gives
$$
 \operatorname{per}(Q+E)-\operatorname{per}(Q)
 \le u^n\left(\prod_i(1+36s_i)-1\right)
 \le u^n\big((101/100)^n-1\big).
$$
At orders 5≤n≤125, the exact six-state powers give per(P)−per(Q) strictly larger than this bound. For n≥126 one has per(Q+E)≤(101u/100)^n, whereas per(P)≥λ^n/4; (λ/(101u/100))^126=(4800/4747)^126>4. These estimates require only the total sum of the long entries. For the weaker common-background comparison at n=4, the explicit difference is 5(E03+E30)+3E03E30 in zero-based indexing. At n=3 there are no long entries and the difference is 4.

The integer program for all 121 smaller orders and the single rational threshold check is 6d76cd752e9bafb1c9353a676772bf790abfa273 (small-background.js). Place 3c8161bfa9286a7ebe54ffe53becda0e44fe70e0 next to it as sector-bounds.js; run node small-background.js.

**Finite orders under arbitrary common rescaling of the true long weights.** For every 3≤n≤45 and t≥0 give each long edge of distance d≥3 weight td. Then the short swap weakly increases the permanent, strictly except at n=4,t=0. Every individual coefficient of the difference as a polynomial in t is nonnegative. Among all 1075 dimension-coefficient pairs, 1026 are positive, 42 tie with positive contributions and 7 are empty for both profiles. In particular these checks cover every long-edge sector at each of the listed orders, including the frequent sectors near r=n.

The per-dimension source b1b62fa09bcf63b7e4895dc7182501e37bfe3e36 (all-sectors.js) uses the earlier exact inner-minor.js and distance-minor.js; their identities are in 0019742712cc4647cd19732975484f8ba24e7e81. Run node all-sectors.js n. It uses positional integer encoding: multiply both short weights by a power of two B>n! n^n. The base-B digit at exponent n−r gives exactly the total original weight with r long edges, since each coefficient is strictly less than B and there are no carries. The sweep transcript is 7d1f8ec8ec3533e9be7ce09333e943c91bbf9f6e.

The arbitrary-matrix theorem has a small total-mass condition, whereas natural unscaled long entries have total mass of order n³. The finite all-coefficient result covers only the stated orders. For all orders the actual unscaled coefficients with r≤max(4,⌊n/2048⌋) are covered by the sector theorem cited above.
