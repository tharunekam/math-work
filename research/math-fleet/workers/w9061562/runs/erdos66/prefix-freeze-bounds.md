# Freezing prefixes in the ordinary-window construction

Use the notation of the cyclic-and-integer-windows argument. For each sufficiently large prime p, put K=Q=W=⌊(log p)^(1/4)⌋, M=Kp², X=QM and T=⌊√Q⌋. The block with index i of B has the residues D_{w_i} translated by iM, with nonincreasing widths w_i=⌊W(i/Q+Q^(−1/2))^(−1/2)⌋.

## Uniform bound for an arbitrary replacement

Let 0≤H<M. For any P⊂[0,H], replace the initial part of B by P and leave V=B∩(H,∞) in place. For every X≤n≤TX and n>2H,

    |r_{P∪V}(n) − r_B(n)| ≤ 4KW (⌊H/p⌋+2).

To see this, write U=B∩[0,H]. Neither P nor U can represent n internally. The difference is twice the signed mixed convolution ((1_P−1_U)*1_V)(n), whose absolute value is at most 2|V∩[n−H,n]|. Write n=qM+r. Since q≥Q and H<M, only fresh blocks q and q−1 can contribute points in this short interval; both have width at most W. Their union is contained in the periodic lift of D_W because M=Kp².

In every aligned strip [vp,(v+1)p), the high digit modulo p² is fixed at v mod p. For any tag j and any d in [0,W), membership requires x²=h_j(v−d) in F_p, where x is the low digit z mod p. This has at most two roots, and each x occurs only once in the strip. Dropping the additional tag congruence only enlarges the count. The strip contains at most 2KW points. The interval [n−H,n] meets at most ⌊H/p⌋+2 strips, proving the inequality.

It follows that the original uniform relative error survives replacing any previous prefix up to H=o(p√log p), since KW is asymptotic to √log p. In particular, choosing a prime between H loglog H/√log H and twice that quantity gives an extra absolute error O(log p / loglog p). The next admissible window starts at X=Θ(H²(loglog H)²/√log H). These scales still leave a multiplicative gap.

## Limit of any uniform statement for arbitrary old prefixes

Suppose H=o(X), H≫p(log p)^(3/4). For large p, T≥4. Complete fresh blocks with index between 5Q/4 and 3Q/2 have widths comparable to W, and cardinality Kp w_i per block. Each point of these blocks occurs in H+1 sliding intervals [n−H,n] with X≤n≤2X. Averaging gives an n₀≥5X/4 such that [n₀−H,n₀] contains at least a fixed positive constant times HW/p fresh points. Freeze P=(n₀−B)∩[0,H]. These reflected points produce twice that many representations at n₀, which exceeds any fixed multiple of log p under the stated hypothesis. For 0≤s≤2H, every pair in P² summing to s corresponds to a pair in B² summing to 2n₀−s. These reflected targets belong to [X,4X] for large p, so the old prefix itself satisfies r_P(s)=O(log p) uniformly. The counterexample imposes no lower bound on old self-counts. It rules out gluing from arbitrary-prefix upper bounds alone.

## Necessary cross-scale mass

For a putative solution r_A(n)~c log n, the previously derived counting law is
μ_H=(H log H)^(−1/2) Σ_{a∈A}δ_{a/H} ⇒ √(c/π) x^(−1/2)dx on compact intervals. Form P=A∩[0,H], V=A∩(H,∞). On any fixed interval [u,v]⊂[1,2],

    (H log H)^(−1) Σ_{uH<n≤vH} 2(1_P*1_V)(n) → ∫_u^v (4c/π) arctan√(t−1) dt.

Indeed, product measures of the rescaled restrictions converge on the triangle where x≤1<y and u<x+y≤v; its boundary has limit measure zero. The mixed-density integral at t is 2(c/π)∫₀^{t−1}(x(t−x))^(−1/2)dx, giving the displayed formula. On the full doubling interval [H,2H] the limiting mixed mass is (2−4/π)c, about 72.676% of total mass. This controls interval averages and leaves individual cross-scale representation counts to be estimated.
