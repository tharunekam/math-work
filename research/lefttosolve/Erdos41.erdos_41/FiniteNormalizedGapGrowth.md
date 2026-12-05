# Unconditional growth of the largest normalized gap in a finite B₃ row

Let 0=a₁<a₂<⋯<a_k be any integer B₃ row, let g_i=a_(i+1)−a_i, and write

    G=max_(i<k) g_i/i²,     D=max_(i≤k) a_i/i³.

There are absolute positive constants c,c' such that, for all sufficiently large k,

    G log(2+G) ≥ c log k,     in particular G ≥ c' log k / log log k.

If the successive gaps are nondecreasing, the cumulative cubic deadline itself satisfies the stronger bound

    D ≥ c' log k.

These are uniform finite bounds. They require neither a common infinite extension of the rows nor a prior lower-density assumption. Translating a finite row by its first entry gives the same gap estimate and only decreases its original nonnegative deadline. For arbitrary rows the first inequality concerns a single gap; it does not prove growth of D.

## A common signed window

We have G≥1. Counting unordered triples with repetitions among the first m entries gives

    m³/18 ≤ a_m ≤ G m³/3   (2≤m≤k).

For the lower bound use binomial(m+2,3)≤3a_m+1; for the upper sum g_i≤G i². Put H=k. Unless G>k^(1/12), which already proves the first conclusion for large k, work with dyadic indices m in

    8k^(1/3) ≤ m ≤ k^(5/12)/4.

There are t≥(log₂ k)/12−6 such consecutive dyadic indices. For sufficiently large k, 2m≤k, a_(m/2)>H, and 4Gm²≤H/2. Call m good if a_(2m)≥2a_m.

For a good m take every unordered pair of indices m/2<i≤j≤m. There are at least m²/8 such pairs. Write s=a_i+a_j. Then s≤a_(2m), and s−H>a_j. In the interval (s−H,s] the row has at least H/(4Gm²)−1≥H/(8Gm²) entries: on [0,a_(2m)] all gaps are at most 4Gm², and an interval containing u entries consists of at most u+1 portions between consecutive row entries. Each chosen a_l is greater than a_j. Thus each triple contributes the signed integer a_i+a_j−a_l in [0,H). These integers distinguish the triples. Indeed equality moves the two negative entries across to give two equal ordinary three-sums. The negative entry of the first triple exceeds its own two positive entries, so it must equal the other negative entry. The two sorted positive pairs then agree. Dyadic index blocks (m/2,m] are disjoint, so the signed values also distinguish the choices from different scales.

Each good scale consumes at least (m²/8)·H/(8Gm²)=H/(64G) integers from the same H-element window. Therefore the number g of good scales is at most 64G (the looser 128G also suffices).

## Many rank doublings must reach twice the previous value

For every dyadic m in the indicated band write R_m=a_(2m)/a_m. The cubic upper and lower bounds give R_m≤48G. If m is not good then R_m<2. The product over all t consecutive m telescopes. Comparing its first and last ranks with the same cubic bounds gives

    8^t/(6G) ≤ ∏ R_m ≤ 2^t (24G)^g.

It follows that t log 4 ≤ log(6G)+64G log(24G). Together with the lower bound on t this proves G log(2+G)≥c log k. For the stated explicit order in k, if G≤log k then log(2+G)=O(log log k); otherwise the bound on G is already stronger.

## Convex rows

Suppose g_i is nondecreasing. For i≤k/2,

    i g_i ≤ a_(2i)−a_i ≤ a_(2i) ≤ 8D i³,

so all gaps in the first half of the row satisfy g_i≤8D i². Also a_(2m)≥2a_m for every relevant m: the m consecutive gaps from m through 2m−1 dominate the earlier m−1 gaps individually. Thus every scale is good.

Apply the signed-window argument to the first floor(k/2) entries, using 8D as its gap-envelope bound. If 8D exceeds floor(k/2)^(1/12) we are done directly. Otherwise there are at least c₀ log k good scales and at most 64·8D, so D≥c' log k. In particular no infinite integer B₃ sequence with nondecreasing gaps can meet a uniform cubic deadline.

The preceding signed packing uses the same exact uniqueness mechanism as SignedPacking.lean. The new estimates use the dyadic *rank* product bound and a finite gap envelope to force sufficiently many admissible scales without assuming a lower cubic count for an infinite set. Convexity supplies the additional control needed to transfer the conclusion to D.
