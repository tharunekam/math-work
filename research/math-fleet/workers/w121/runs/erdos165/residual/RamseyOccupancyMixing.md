# A counterexample near the Ramsey scale for an occupancy-based upper-bound strategy

For a triangle-free graph G, let α be its independence number, μ the expected size of a uniform independent set, n its order, and δ its minimum degree. The graph families below disprove a uniform lower bound α/μ ≥ 2−o(1) in classes much narrower than minimum degree tending to infinity. They do not determine the asymptotic equivalent of R(3,k).

For every fixed C>0 there are maximal triangle-free graphs with vertex connectivity tending to infinity, δ→∞, α/n→0 and

    liminf n log(α)/α² ≥ 1/[2(1+C)²],
    limsup α/μ ≤ (1+C)/(1/2+2C/3) = 2−2C/(3+4C).

For each ε>0 one can therefore require n log(α)/α² ≥ 1/2−ε for all sufficiently large graphs in the family and still obtain a strict constant gap below 2. The size of that gap can depend on ε. This does not give a constant gap at coefficient tending to 1/2.

## The two components

Use Hefty, Horn, King and Pfender to take a triangle-free graph B on (1/2+o(1))k²/log k vertices with α(B)<k. If their lower-bound witness is larger, take the required induced subgraph. Every degree is less than k. Iteratively delete vertices of current degree below d=floor(k^(1/3)). The induced graph on all removed vertices is (d−1)-degenerate in their deletion order. It is d-colorable, has independence number less than k, and hence has fewer than kd vertices. Saturate the surviving graph internally by adding edges as long as triangle-freeness is preserved. Its independence number is still below k, and all neighborhoods are independent, so the saturated B′ has maximum degree at most k. It has minimum degree at least d and the same leading order. Davies, Jenssen, Perkins and Roberts therefore give μ(B′)≥(1/2−o(1))k.

## Preserving the independent-set distribution after saturation

Take N=floor(Ck) disjoint matching edges L_iR_i with no edges to B′. Greedily color B′ using q≤2√|B′|+2 colors. Indeed, repeatedly remove the neighborhood of a vertex of degree at least ceil(√|B′|), coloring that independent neighborhood with one fresh color. At most √|B′| such removals occur, and the remaining graph is greedily colorable. Hence q=O(k/√log k). Let t=floor((log k)^(1/4)).

Create the following vertices, called hubs, with no edges among them.

1. For each color class, add t hubs with neighbors the class and all L_i, and t hubs with neighbors the class and all R_i.
2. Number the matching edges by distinct binary strings of length ceil(log₂ N). For each bit position, add one hub joined to L_i if that bit is zero and R_i otherwise, and another hub with the complementary choices.

There are h=2tq+2ceil(log₂ N)=o(k) hubs. Every hub has an independent neighborhood and touches exactly one endpoint of each matching edge. Thus the graph is triangle-free. Every nonedge whose endpoints are both ordinary vertices already has a common neighbor:

- Two vertices in B′ have a witness by its internal saturation.
- A vertex in B′ and any matching endpoint have a witness among the hubs of its color.
- Two matching endpoints on the same side share a color hub. Opposite endpoints with different indices share a bit hub because their index strings differ somewhere.

Complete this graph greedily to a maximal triangle-free graph. Every edge added touches a hub, since the witnesses above persist. Consequently the induced graph on the ordinary vertices remains exactly B′ plus N disjoint edges.

After deleting fewer than t vertices, at least one matching edge survives intact since N≥t. Every surviving hub touches that edge. Every surviving vertex in B′ and every remaining matching endpoint is adjacent to at least t hubs before deletion. Hence any surviving vertex reaches that edge. Vertex connectivity is at least t before completion and stays at least t after it. Minimum degree in B′ is at least d, and each matching endpoint has at least tq incident hubs. Since q≥|B′|/k, this also makes the final minimum degree at least d for large k.

Let Z_B count the independent sets of B′. Independent sets using no hub have count exactly Z_B 3^N, and their conditional mean is μ(B′)+2N/3. For any one specified nonempty subset of occupied hubs, at most Z_B 2^N ordinary choices survive, because any of its hubs forbids one endpoint of each matching edge. Summing over hub subsets gives a probability of occupying a hub at most (2^h−1)(2/3)^N, exponentially small in k. The full graph therefore satisfies α≤k+N+h and μ≥(1/2+2C/3−o(1))k. Its order is (1/2+o(1))k²/log k. In particular α is of order k and log(α)/log(k)→1. This proves both displayed bounds. The pruning threshold k/log²(k) works with the same estimates.

## Unrestricted-ratio infimum at small independence density

For any fixed connected nonempty triangle-free H and positive activity λ, use N=floor(k^(3/2)) base copies of H in place of the matching. For each color of B′ and each vertex v of H, attach t independent hubs, each adjacent to the color and to all N copies of v. Add O_H(log N) more hubs with one nonempty independent subset chosen in each copy. They can be chosen so each nonedge among the copies has a witness. To see existence, independently sample a uniform nonempty independent set of H in each copy for each hub. Any two nonadjacent vertices in one copy have probability bounded below by a positive constant, depending only on H, of being selected together. For vertices in different copies the probability is a product of two positive marginals. A union bound over O_H(N²) pairs establishes the required cover. Ordinary B′–copy nonedges are covered by the color-and-type hubs. Saturation again adds only hub-incident edges.

The number of hubs is o(N). For each hub, avoiding its neighbors in any one copy has probability at most ρ=max_v Z_{H−v}(λ)/Z_H(λ)<1 in the unconditioned product measure. Thus the weight using any hub divided by the weight using no hubs is at most (1+λ)^h ρ^N=o(1). When all hubs are empty the measure is the product law of B′ and N iid copies. The ordinary maximum is between Nα(H) and Nα(H)+k, plus at most h additional vertices from hubs. Both the maximum and the mean are therefore asymptotic to N times their values on H. Minimum degree tends to infinity. To check vertex connectivity ≥t, after fewer than t deletions there is an intact H copy since N≥t. Every hub touches it, every other core vertex has t type hubs, every surviving B′ vertex has t color hubs, and H is connected.

Total order is still asymptotic to k²/(2log k) and α=O_H(k^(3/2)), hence α/n→0. This yields the unrestricted infimum of α/μ_λ among triangle-free graphs even after requiring maximality, vertex connectivity tending to infinity, and independence density tending to zero. A disconnected base has ratio equal to a μ_λ-weighted average of its nonempty components' ratios, so connected bases suffice. This last assertion prescribes no lower bound on n log(α)/α².

For any fixed H, the same construction with N=floor(Ck), C a positive fixed constant, has a strictly positive limiting lower Ramsey coefficient, at least 1/[2(1+Cα(H))²]. At activity one its limiting upper maximum-to-mean ratio is at most [1+Cα(H)]/[1/2+Cμ(H)]. At any fixed activity one may instead omit the nonnegative contribution from B′ to bound the ratio by [1+Cα(H)]/[Cμ_λ(H)]. Given H and any tolerance, choosing C sufficiently large and then keeping it fixed approximates the base ratio from above with a positive lower coefficient. This coefficient can depend on the tolerance. Taking C to infinity within a single family gives no uniform positive coefficient.

## Sources and scope

- Hefty, Horn, King and Pfender, Improving R(3,k) in just two bites, arXiv:2510.19718. https://arxiv.org/abs/2510.19718
- Davies, Jenssen, Perkins and Roberts, On the average size of independent sets in triangle-free graphs, Proceedings of the AMS 146 (2018), 111–124, Theorem 1 and Conjecture 2. https://arxiv.org/abs/1606.01043
- The prior disproof of the original minimum-degree conjecture via regular products is in The Problem Is the Problem, Appendix C.3. https://arxiv.org/abs/2608.16977
- The working branch's HubTransfer.md proves the arbitrary-base lift. The matching case above permits direct counting even after saturation.

These constructions leave the upper bound on R(3,k) open. They show that high connectivity, saturation, small independence density, and any fixed coefficient just below 1/2 are insufficient by themselves to force a uniform maximum-to-mean ratio of two.
