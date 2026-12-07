# An exact perturbed-reference Gibbs plane at order 28

For a positive distance profile h with h(0)=0, let P_h be its permanent. Choose a permutation with probability equal to its product of h-entries divided by P_h. Let W_d be P_h times the expected number of edges of distance d. Positivity and Jensen give, for each positive labelling f,

    P_h log(per(f)/P_nat) >= P_h log(P_h/P_nat) + Σ W_d log(f(d)/h(d)).

For a prefix fixing f(d_i)=i, rearrangement minimizes the free contribution by assigning the increasing free labels in decreasing order of W_d. The implementation rounds logarithms downward after the exact choice of this permutation. The 70-bit log enclosures are those of the existing normal verifier. If the lower bound is strictly positive it proves the required strict comparison.

The coefficient is W_d = 2 h(d) Σ_{i=0}^{n-1-d} per(h with row i and column i+d omitted). Simultaneous reversal followed by transposition identifies the i term with its n-1-d-i partner. Thus 196 first minors and the base permanent give the n=28 plane. The integer sum of all W_d must equal 28P_h. The sparse rank-two transfer used to recompute those minors is pinned at 150a43bd522c5ff170d987d9331dc3c3b9c87035.

For h=(0,2,1,3,4,...,27), P_h = 97854901305362733497976721103134192636473990413418413081. For the nine-distance prefix (2,1,3,4,5,6,7,8,9) the lower bound on log(per(f)/P_nat) is at least 0.001086769572 for **every** completion. This is 18! strict labelings at once. For the ten-distance prefix continuing with 10 the bound is at least 0.004647611815. The full Gibbs plane, not a monotonicity claim about the earlier weights, is needed at nine distances.

The companion mixed checker forwards every exact-reference leaf as unresolved to the original partition verifier, which checks all ordinary leaves, the prefix disjointness and the exact total factorial mass. A second pass recomputes the strict bound of each new leaf and transfers only that leaf's exact factorial mass from unresolved to strict.
