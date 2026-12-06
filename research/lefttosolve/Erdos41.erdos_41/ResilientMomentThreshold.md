# The sharp random threshold for each fixed number of erasures

Fix an integer t≥0 and real x. Retain each parameter of the cubic moment curve in F_q³ independently with probability p, where

    λ=q²p⁵/12 = 3 log q + t log log q + x.

As q tends to infinity in characteristic greater than three, the number of ambient outsiders that can be inserted after deleting at most t sampled sites converges to Poisson(3^t e^{−x}/t!). The probability that every such deletion preserves the unique completion G tends to exp(−3^t e^{−x}/t!). The deletions witnessing vulnerability may differ for different outsiders.

## Uniform joint vulnerability

Use the [five-site hypergraphs H_w and their overlap bounds](RandomMomentCompletionThreshold.md). For any fixed r distinct outsiders, the union has expected number of retained edges rλ+o(1), pair-dependence sum o(1), maximum degree O_r(q), and pair codegree O_r(1). It follows by Janson and Harris that the chance of seeing no edge is exp(−rλ+o(1)). The same estimate holds after deleting any fixed O(1) vertices: only O_r(q) potential edges were lost. All estimates below are uniform in the choice of the outsiders.

First consider deletions intended to destroy five-site witnesses alone. If an H_w has a vertex cover of size at most t in the sample then a maximum vertex-disjoint matching among its sampled edges has size h≤t and hits every sampled edge. For each of the r outsiders select such a maximal matching. Their union U contains at most 5rt vertices. Given retention of U, all other edges avoiding U behave as before, so the probability that none is retained is exp(−rλ+o(1)).

For any prescribed list of matching sizes h_i≤t, upper-bound the sum of probabilities of retaining the chosen supports by listing each matching in order and dividing by ∏h_i!. If a newly chosen edge avoids all previously listed sites, the sum of its extra retention weights is at most |H_w|p⁵=λ+o(1). If it intersects those sites in exactly one vertex, the extra weight summed over such choices is O_r(qp⁴)=o(1). If it intersects in two or more, there are only O_{r,t}(1) choices by the codegree bound, including any completely contained edges, so their total extra weight is O_{r,t}(1). Thus for each new slot the total is at most λ+O_{r,t}(1). The joint vulnerability probability is at most

    (1+o(1)) exp(−rλ) λ^{rt}/(t!)^r.

Indeed the term with all h_i=t dominates the finite sum. This bound remains valid when a fixed O(1) forbidden set of sites is removed from the hypergraphs in advance.

For the matching lower bound, pick t edges in each prescribed hypergraph with the following conditions. They are disjoint across all lists, no chosen edge belongs to another of the r hypergraphs, and the only union-hypergraph edges entirely contained in their vertices are the chosen ones. In sequentially selecting each edge, only O_{r,t}(q) of its Θ(q²) choices are excluded. Edges meeting previously chosen sites cost O_{r,t}(q), and edges belonging to two hypergraphs do as well by the shared-edge estimate. To exclude newly contained extra edges, one that uses at least two old vertices has O_{r,t}(1) choices, and if it also uses a new vertex then the new selected edge containing that vertex has O_r(q) choices. An extra edge using exactly one old vertex has O_{r,t}(q) choices and requires the selected edge to contain its four new vertices, for which there are O_r(1) choices. If it uses no old vertices it is the new selected edge itself. Induction gives (1+o(1))∏|H_{w_i}|^t/(t!)^r admissible unordered lists.

Given the retention of their 5rt vertices, the chance that no edge disjoint from them is retained is exp(−rλ+o(1)). The chance of an additional intersecting edge is o(1), even conditional on this avoidance. In fact it is bounded by O_{r,t}(qp⁴+p), because intersecting-but-not-contained edges meeting the sites in exactly one position cost O(qp⁴), and all the others cost O(p). Harris negative correlation between this increasing event and the decreasing disjoint-edge avoidance bounds its conditional probability by its unconditional value on the still-independent remaining sites. Thus the probability of obtaining exactly the chosen edges, and no others, is p^{5rt}exp(−rλ)(1+o(1)). These exact-list events are mutually exclusive. For each such sample one can delete one vertex per edge of an individual list and destroy all its five-site witnesses. This proves the matching lower asymptotic.

## All possible B₃ collisions

The joint asymptotic implies factorial moments of the number of five-site-vulnerable outsiders converge to those of Poisson(3^t e^{−x}/t!), since λ^t e^{-λ}∼q^{-3}3^t e^{-x}. Other collisions have support of size j≤4 among the sampled curve points. Across all outsiders there are O(q^j) such records. Conditional on retention of the j sites of one record, an outsider vulnerable to t erasures still has matching number at most t in its five-site hypergraph restricted away from those j sites. The preceding one-outsider upper bound on this independent restricted hypergraph is O_{t,x}(q^{-3}). Summing O(q^{-3})(qp)^j over j≤4 gives o(1). With probability tending to one no five-site-vulnerable outsider has any such additional obstruction. This proves the limiting distribution for full B₃ insertions.

At t=0 one recovers the [ordinary Poisson law](RandomMomentCompletionThreshold.md). When the tolerated number of erasures is a fixed fraction of the entire seed, a different sampling size Θ(q^{3/4}) is necessary and sufficient for some absolute fraction, as shown in [SparseMomentDefiningSets.md](SparseMomentDefiningSets.md).
