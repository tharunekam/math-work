# Residual carrying mass on arbitrary support

Let nonnegative weights p_i on one side of a bipartite orientation sum to A. Let B>1 be opposite mass, U_i∈[0,B], r_i=(1−U_i)_+, u_i=(U_i−1)_+, Z=Σp_i r_i, D=Σp_i r_i², T=Σp_i u_i and E=Σp_i u_i². Use a zero term for 0/0. Then

    Z²/D+T²/E ≤ A,
    E ≤ (B−1)T,
    D[A(B−1)−T] ≥ (B−1) Z².

Weighted Cauchy on the two disjoint positive supports gives Z²/D≤Σ_{r_i>0}p_i and T²/E≤Σ_{u_i>0}p_i. The pointwise inequality u_i²≤(B−1)u_i gives the second bound. Alternatively T≤(B−1)Σ_{u_i>0}p_i, so the residual-carrying mass is at most A−T/(B−1), which proves the last bound including when T=0. The result needs no stationarity assumption or marked-row bound. If at most s clipped vertices are excessive, separately T≤s(B−1); only this latter scalar upper bound uses the count of strictly excessive vertices. The denominator floor from FINITE_TRACE_PROJECTION.md can therefore be used at all support sizes and numbers of excessive vertices.

Run `node verify_residual_capacity.mjs` for exact controls (the code scales the threshold to positive integers).