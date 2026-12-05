# A reduction to internally supported pentagon edges

For a finite C₄-free graph let N₅ be its number of unoriented simple cycles of length five, and let a be its independence number. For an edge e, its pentagon load is the number of these cycles through e. Four-cycle exclusion gives a different opposite vertex for every cycle at e, so every load is at most the graph order. In particular, a fixed power bound for order gives the same upper bound on average load.

Conversely, suppose there exist K and 0<η≤1 such that every finite triangle-free C₄-free graph satisfies N₅ ≤ K |E| a^(2−η). This alone implies an order bound with exponent 2−η/3 on the same class, and hence a fixed power saving for the Ramsey root by the verified R2 equivalence. The same implication holds on the entire C₄-free class allowing triangles if the assumed average-load estimate is available on that class.

## An average-load lower bound

Let H be an induced subgraph of minimum degree d≥3, independence A, and m edges. At a vertex of degree t, the exact second sphere has M≥t(d−2) vertices. Edges inside its individual branches form a matching, and every other sphere edge corresponds to a true pentagon through the center. If P(v) counts these pentagons, random-order local minima in the sphere give

    2P(v) ≥ M(M/(A−1)−2) ≥ t(d−2)(d(d−2)/(A−1)−2).

For the second inequality, if the last factor is negative use P(v)≥0 instead. Otherwise both factors of the first product dominate the corresponding factors in the second. We have A≥2 since C₄-free neighborhoods consist of matchings and isolated vertices. Sum over v. Since the sum of degrees is 2m and the sum of P(v) is 5N₅, this gives

    d(d−2)² ≤ (A−1)(2(d−2)+5 N₅/m).                              (1)

Use (1) on an induced subgraph realizing degeneracy D, with d=D and A≤a. We have d≤2a. The proposed inequality for N₅ therefore gives (d−2)³ ≤ (4+5K) a^(3−η), for d≥3; smaller d cause no difficulty. Greedy coloring yields the claimed order estimate since n≤a(D+1). This needs only an average over the edges of each induced graph.

## A surviving subgraph all of whose edges are supported internally

Suppose there were no fixed power saving on triangle-free C₄-free graphs. Then there would be a sequence with a→∞ and n≥a^(2−o(1)); the elementary quadratic bound gives n≤O(a²). Trim first to degree at most 2√n+1 and then greedily remove closed neighborhoods about vertices of remaining degree below floor(n/(4a)), as in spanning-pentagon-factor.md. This leaves an induced H of order at least n/4, minimum degree d≥floor(n/(4a)) and maximum degree Δ≤3√n. All estimates below also work for C₄-free graphs with triangles in such a sequence.

For d≥4 and d²≥8a every center has M≥t d/2≥4a. Thus P(v)≥M²/(4a)≥t d³/(16a). Summing yields N₅(H)/|E(H)|≥d³/(40a). These degree conditions eventually hold along the sequence. Choose L=floor(d³/(80a)). Iteratively remove any edge on fewer than L pentagons in the *current* edge subgraph. Each removal destroys fewer than L as-yet-undestroyed pentagons. Consequently at least half the initial pentagons survive all removals. Remove isolated vertices at the end and call the resulting graph F. Every edge of F lies on at least L pentagons made entirely of F-edges. In this range L≥a^(2−o(1)).

Let J restore all original adjacencies on V(F). It is induced in the original graph, so α(J)≤a. Any surviving edge has L distinct opposite vertices, giving |V(J)|≥L. Moreover a surviving edge xy has at most (d_F(x)−1)(d_F(y)−1) opposites: two distinct opposites cannot use the same pair of intermediates, by four-cycle exclusion. Hence δ(F)≥1+L/Δ and in particular δ(F)≥a^(1−o(1)). The elementary quadratic order bound for J shows α(J)≥a^(1−o(1)) as well. We have retained a near-quadratic induced graph with a spanning subgraph of large minimum degree, every one of whose edges lies on a near-linear number of internally surviving pentagons. This statement makes no bound on α(F).

There is a complementary restriction on restored edges. Let S be any independent set of F and let Q be any subgraph of J[S]. Each Q-edge was deleted in the peeling process. Assign each pentagon of Q to its earliest deleted edge. Every assigned pentagon existed when that edge was removed, so fewer than L pentagons are assigned to it. Thus N₅(Q) ≤ L |E(Q)| for every such Q. Equivalently every nonempty edge subgraph of J[S] has an edge supported by fewer than L internal pentagons, witnessed by its first deleted edge.

It remains to rule out this internally supported near-quadratic regime, or otherwise establish a fixed reduction in the average pentagon load. Neither the peeling argument nor the spanning-factor construction supplies that estimate.

## An exact criterion using the largest minimum edge load

Let κ(G) be the largest minimum pentagon load over all nonempty edge subgraphs of G, with value zero when G is edgeless. In any subgraph Q, peeling edges in order of current minimum load shows N₅(Q)≤κ(G)|E(Q)|. From (1), writing x=d−2 for a degeneracy core of G with d≥3 gives x³≤2ax+5aκ(G). If x²≥4a, this implies x³≤10aκ(G). Otherwise x<2√a. Thus every C₄-free graph satisfies

    n ≤ a[3+max{2√a, (10aκ(G))^(1/3)}].

A uniform bound κ(G)≤C a^(2−η) implies an order exponent max(3/2,2−η/3). In the other direction, κ(G)≤n follows from the distinct opposite vertices. The existence of a fixed power saving on κ is consequently equivalent to the desired saving on order, on either the full or the triangle-free C₄-free class. The new upper-bound condition is weaker than bounding the largest individual edge load. An arbitrary number of pentagons glued along one common edge, with disjoint remaining vertices, has κ=1 and unbounded maximum load.

## Size retained and nested subgraphs

Writing m' for |V(F)|, a C₄-free graph on m' vertices has O((m')^(3/2)) edges by counting length-two paths. Every edge has at most m' opposites. Thus N₅(F)=O((m')^(5/2)). The surviving count is at least half N₅(H), which is at least a constant times n d⁴/a since H has order at least n/4 and minimum degree d. With d≥floor(n/(4a)) this gives m'≥c'(n/a)² in the near-quadratic regime.

For each integer L≥1 the surviving edge set Core_L(H) is unique. Any subgraph whose edges all have internal load at least L survives every deletion step by induction, and the final edge set itself satisfies the condition. This characterization also gives Core_L(H)⊆Core_l(H) for 1≤l≤L. Choose an edge e in Core_L(H) and let S be its opposite vertices *within that core*. Then |S|≥L and H[S] has independence at most a, even if the core itself has a larger independence number. A degeneracy subgraph of H[S] has minimum degree at least |S|/a−1. If L/a^(3/2) tends to infinity, the counting and peeling argument inside this subgraph gives a new nonempty edge subgraph inside S with internal minimum load at least a constant times L³/a⁴. For any lower threshold l furnished this way with l≤L, both the earlier core and the new subgraph belong to the same global Core_l(H). At any fixed nesting depth along a putative sequence n=a^(2−o(1)), the thresholds stay a^(2−o(1)). This gives synchronized internal pentagon support along the chain; it does not provide a uniform bound for all depths.

The finite script pentagon_edge_peeling_check.py independently enumerates simple pentagons, applies every integer load threshold and charges each discarded cycle to its first removed edge. Its 675 cutoff runs on 619 graphs include a Petersen core with attached pentagons, two finite polarity graphs, and a family sharing a single edge. Results are in pentagon_edge_peeling_results.json.

## Chromatic number in the surviving subgraph

In a putative near-quadratic sequence put b=a²/n, so b=a^o(1) and b tends to infinity by the classical logarithmic upper bound. Fix any real r>0. Choose the smaller peeling threshold L=floor(a²/b^(3(r+2))). This is eventually below d³/(80a). The survival and retained-order bounds still apply, so |V(F)|≥c a²/b². For any independent S of F, its induced graph in the ambient H has independence at most a and κ(H[S])<L. Applying the criterion to H[S] gives |S|≤C a²/b^(r+2): here (aL)^(1/3)≤a/b^(r+2) and sqrt(a)=o(a/b^(r+2)). It follows that χ(F)≥c' b^r. Thus every surviving edge can retain a^(2−o(1)) internal pentagons while F itself has arbitrarily large fixed powers of b as a chromatic lower bound. The argument makes explicit which independence estimates apply to H[S] and which apply to F.
