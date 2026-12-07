# Global allocation of short cubic rank spans in an arbitrary integer B₃ row

Let A be a nonempty ordinary B₃ subset of the nonnegative integers. Let M(L) be the maximum number of its points in any closed integer interval of diameter L. Let G(H) count all positive site pairs with gap at most H, anywhere in the set. For nonnegative integer H,L,

    (M(L)−1)(G(H)+1) ≤ L+2H.                               (1)

All counts apply to the entire row, without a cubic price assumption.

**Gap finiteness and the two orientations.** B₃ implies B₂ by padding an equality of pair sums with a fixed element and canceling it from the resulting multiset equality. If b−a=d−c>0, this gives {b,c}={d,a}, and b≠a forces b=d and a=c. Thus positive site gaps have unique representing pairs and G(H)≤H even for infinite A. The maximum M(L) is attained because there are only finitely many possible values for an interval count.

Take a maximizing anchor set F⊂[u,u+L] of M=M(L) sites. For each of the 2G(H) oriented short pairs (a,b), take every anchor z∈F different from a. The signed label z+b−a is an integer in [u−H,u+L+H]. It lies outside A: equality to x∈A would give {z,b}={a,x} by B₂, contradicting z≠a and b≠a. The label also determines the negative site and the unordered pair of positive sites. Indeed comparing z+b−a and z′+b′−a′ gives a B₃ equality {z,b,a′}={z′,b′,a}. The occurrence of a on the right must match a′, and cancellation then gives {z,b}={z′,b′}. Thus each available label has at most two ordered preimages including repeated positives. The number of inputs is at least 2G(H)(M−1); the number of labels is at most L+2H+1−M, since all M anchors are excluded. This proves (1). The preceding one-sided anchor and signed-uniqueness foundations are in [SignedPacking.lean](SignedPacking.lean). Both orientations here permit an anchor interval at every physical location, including among the pair endpoints.

**Exact start counts and adaptive lengths.** For an increasing enumeration define r_i(H) to be the number of later sites at distance at most H from a_i. Then m=max_i r_i(H)=M(H)−1 and Σ_i r_i(H)=G(H). Consequently

    Σ_i r_i(H)² ≤ 3H−m.                                    (2)

The same statement holds for counts of earlier sites. If S_s(H) counts all ranks i with a_(i+s)−a_i≤H, then whenever S_s(H)>0 one has

    s² S_s(H)+s ≤ 3H.                                       (3)

These allocation bounds apply even when the short rank windows overlap. For any K≥1 and C>0, the total number of endpoint ranks that begin at least one price-C interval of any positive integer length s≤K is at most 48 C K; the same holds for ending ranks. Indeed group lengths by m=2^j≤s<2m. A qualifying start then has r_i(floor(8Cm³))≥m, so there are at most 24Cm such ranks in this group by (2). The sum of the powers m through K is less than 2K. For ranks lying anywhere inside a qualifying interval, use d_i=r_i⁺+r_i⁻, so Σ d_i²≤12H. Every rank in an interval of width at most H and rank length s has d_i≥s; hence at most 192CK ranks lie anywhere in these intervals, including endpoints.

In particular, take any κ(n)=o(n). On each dyadic shell [R,2R], an o(1) fraction of ranks can lie anywhere in any price-C interval of rank length at most κ(i), uniformly in the row. Use K=max_(R≤i≤2R)κ(i)=o(R). This is an ordinary rank-frequency statement on a single shell. It implies the corresponding initial and moving logarithmic frequency limits. With rank length and cap fixed it is quantitatively stronger at very short relative widths than the separate inverse-square-root displacement bound, while [UncappedTiledRankIncrement.md](UncappedTiledRankIncrement.md) gives explicit smaller numerical thresholds at several fixed widths.

**Adaptive reciprocal estimate.** At any distinct finite ranks i choose an earlier point at rank distance s_i≥1 and physical distance h_i>0. For every X≥1, (2) gives Σ_(h_i≤X) s_i²≤3X, using backward degrees. Write h₋ and h₊ for the smallest and largest chosen distances. Partial integration yields

    Σ_i s_i²/h_i ≤ 3(1+log(h₊/h₋)).

For a direct bound on one relative width ε∈(0,1), choose H_i=C ε³ i³ and endpoints i with a_i−a_(i−floor(εi))≤H_i. For any X between the minimum and maximum H_i, the same backward-degree inequality bounds Σ_(H_i≤X) floor(εi)² by 3X. Partial integration and floor(εi)=(1+o(1))εi at late ranks therefore give an upper moving logarithmic frequency of at most 9 C ε. The additive endpoint term 3 and any fixed initial ranks vanish after division by the logarithmic width. This applies uniformly to varying finite rows.

**Dependence on the parameters.** At s=1 take distinct positive odd gaps d_j≤H. Put the two points M·4^j and M·4^j+d_j in block j, with M>3H. Three-sum equality first fixes the multisets of block indices by the radix-4 high digits. The remaining equality is a signed relation among the d_j with total absolute coefficient mass at most three, since a change inside one fixed block uses one copy on each side. Parity excludes odd mass. Mass two can cancel only copies of the same gap, since the positive gaps are all distinct. Hence the complete row is B₃ and has order H short adjacent pairs, validating the linear dependence on H at fixed s. For the rank factor, arbitrarily large primes p>3 yield p-site B₃ blocks in [0,10p³] by encoding (t,t²,t³) modulo p in radix 3p. Equality of three sums implies equality of all three moments and hence the multisets by Newton's identities. With s=floor(p/2), order s starting ranks thus have span O(s³). These examples give the two separate order lower bounds.

The [independent finite audit](verify_global_short_spans.js) enumerates every B₃ row containing zero in [0,40] and checks all L,H∈[0,40] plus all rank lengths. The [receipt](receipts/global-short-spans.json) covers 13,679 rows, 22,994,399 cross-width comparisons, and 1,927,246 fixed-length checks.
