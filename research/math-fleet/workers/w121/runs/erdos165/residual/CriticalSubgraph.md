# Which graphs suffice for the sharp upper bound?

The saturation examples in RamseyOccupancyMixing.md show why an upper bound cannot simply apply a ratio of two to every near-Ramsey graph below coefficient 1/2. A hypothetical counterexample on the upper-bound side has an additional property after passing to an induced subgraph.

Fix c>1/2 and an increasing function f on nonnegative integers agreeing with f(a)=c a²/log a for a≥3. Suppose a triangle-free graph G has |G|−f(α(G))>0. Among the induced subgraphs choose H maximizing |H|−f(α(H)). Write a=α(H). For every X⊆V(H), put b=α(H−X). By comparing the two objective values,

    |X| ≥ f(a)−f(b).

The statement also applies to a sequence. If the initial surplus tends to infinity, as it would under violations at a larger fixed coefficient, then a→∞ because every triangle-free graph with bounded independence number has bounded order. H retains a positive surplus at coefficient c. Thus the sharp root will follow if for every c>1/2, all sufficiently large triangle-free H satisfying this deletion inequality have |H|≤f(α(H)). The maximization uses no assumptions about occupancy.

Taking X=N_H[S], the closed neighborhood of an independent t-set S, leaves independence number at most a−t. Therefore |N_H[S]|≥f(a)−f(a−t). In particular degree(v)+1≥f(a)−f(a−1)=(2c+o(1))a/log a for every vertex. Conversely, in the saturated matching construction, deleting the 2N core endpoints and all h hubs recovers the original graph B′ and decreases the independence number by at least N. This last fact follows by taking an independent set in B′ together with one endpoint from every matching edge, with no hub selected. For N=floor(Ck), C>0 fixed and a of order k, this reduces α by order k for a deletion of O(k) vertices. The required difference f(a)−f(a−N) is of order k²/log k. Thus the constructed examples violate the critical-subgraph condition by an unbounded factor, leaving this restricted path open.

A related sufficient condition is that every hypothetical counterexample contain an induced subgraph H on (1−o(1))|G| vertices satisfying α(H)≥(2−o(1))μ(H). Its maximum degree is at most α(G); the Davies–Jenssen–Perkins–Roberts occupancy bound would then force α(G)≥(2−o(1))|G| log(α(G))/α(G). The remaining mathematical task is to prove a genuine structural or counting bound on critical graphs. The deletion comparison alone cannot supply it.
