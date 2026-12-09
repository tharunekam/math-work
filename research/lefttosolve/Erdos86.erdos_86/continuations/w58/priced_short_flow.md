# Short, diffuse vacancy-price flow certificates at cofinal priced optima

Written proof with exact finite replay, not a hard-coverage repair theorem or a proof of CofinalSparseWitnesses.

## The direct finite-price dual

Fix a square-free graph on Q_n, n>=2, a direction i, K=2^(n-1) crossing sites, T its retained crossing sites, C the complementary sites, and U,V their ambient even/odd site parities. As in sequential_coverage.md, L is the graph of double retained horizontal copies, Z the graph of double absent copies. They are disjoint. T is independent in L. Write z=e_Z(C). Fix lambda>=0 and mu=4 lambda/(n-1). The raw priced objective is e(H)-mu*empty(H), so optimizing only the crossing row is exactly minimizing |C|+mu*z over L-independent T.

Put unit arcs source -> U and V -> sink, infinite L arcs U -> V, and capacity-mu Z arcs V -> U. Infinity may be replaced by any number greater than K/2. For a cut with source side S=(T intersect U) union (C intersect V) (together with the source), the finite capacity is exactly |C|+mu*z. Conversely any minimum cut is of this form: choosing either parity as T gives capacity K/2, so no minimum can cut an infinite L arc. Hence the maximum flow equals the optimal row cost, and the difference from the current cut is exactly the maximum raw priced gain by changing the row.

Delete flow cycles and decompose a flow of value F into simple source-sink paths. Every path alternates L,Z,L,...,Z,L; if it has q Z arcs it has q+1 L arcs. Therefore if W_Z and W_L denote their total weighted masses,

    F <= K/2, W_L=F+W_Z, W_Z<=mu*|Z|<=2 lambda K,
    W_L+W_Z<= (1/2+4 lambda) K.                           (1)

In addition every site has total entering and leaving flow at most 1+(n-1)mu=1+4 lambda, by conservation and the capacities of its incoming Z/source arcs (even sites) or outgoing Z/sink arcs (odd sites). Thus no retained L arc has unbounded load at a fixed price, even though its formal capacity is infinite.

## Restricting good transverse coordinates

Freeze any s transverse axes A, m=n-s>=2. Drop L and Z arcs in A, obtaining a disjoint union of the site networks of the 2^s actual facets. Let Z_A be the surviving Z edges, z_A their number internal to C. Let D_A be the normalized absolute priced facet deficit from priced_cofinal_blocks.md, with each facet scored using lambda and its own dimension m. Use mu'=4 lambda/(m-1). The sum of row-improvement gaps of these restricted networks, at mu', is at most K D_A, because each row improvement is an allowed graph modification in its facet.

Let F_A(mu) be the maximum flow on the restricted networks at the original price mu. Changing capacity mu' to mu decreases every cut by at most (mu'-mu)|Z_A|. The value is Lipschitz with that bound. The current cut in the original full network has capacity B=|C|+mu*z. Consequently

    B-F_A(mu) <= K D_A + mu(z-z_A)
                       + (mu'-mu)(|Z_A|-z_A)
              <= K [D_A+4 lambda s/(n-1)].               (2)

For the last line, z-z_A<=s K/2, |Z_A|<= (m-1)K/2. This proof applies even to a nonoptimal original row. The restricted flow, extended by zero on forbidden arcs, is a feasible dual flow in the original network.

For integer r>=1, discard from its path decomposition every path using at least r Z arcs. By (1) the lost value is at most 2 lambda K/r. The remaining flow has paths of at most 2r-1 internal site arcs and gap from the original current cut at most

    K [D_A+4 lambda s/(n-1)+2 lambda/r].                  (3)

## Short, diffuse dual at exact priced cofinal optimizers

Take the sequence in priced_cofinal_blocks.md with good axes all but o(n), k growing and k/n->0 (increase the selected dimensions if necessary), and D_A<=epsilon_n->0 uniformly for every set of at most k good axes. Fix ANY row i. For any nonnegative cost vector on the good transverse axes of total one, forbid its k highest-cost axes (there are more than k for sufficiently large n). The remaining weights are at most 1/(k+1). Equations (1)-(3) construct a short-path flow with gap at most K delta, where delta=epsilon_n+4 lambda k/(n-1)+2 lambda/r, and weighted internal-arc load at most K(1/2+4 lambda)/(k+1).

The compact polytope of nonnegative short-path weights satisfying these capacity and gap bounds therefore contains a flow whose internal-arc load in EVERY good transverse direction is at most K(1/2+4 lambda)/(k+1), simultaneously. Indeed, if its convex set of load vectors misses the closed coordinatewise upper box, separation supplies a nonnegative cost vector of total one for which every eligible load vector violates that bound. All path and capacity conditions survive convex combination. This holds independently for each row i, including exceptional rows. No common flow across rows is claimed. Choosing r growing gives o(K) gap and o(K) good-direction load, with bounded-length approximation at any fixed accuracy by first taking r sufficiently large.

## Routing almost all priced vacancy mass through paths with one cut crossing

For any feasible cycle-free path flow at the original price, let G=B-F be its gap at the current cut. Let H be the sum of the forward unused capacities of that cut and J the flow crossing it backwards. Conservation gives exactly G=H+J. A path crossing backwards b>=0 times crosses forwards b+1 times. Thus paths with b>=1 contribute at most 2J total mass to forward cut arcs. The only forward cut arcs are the source/sink arcs for C and the Z arcs corresponding to vacancies. In particular the sum, over all missing crossing sites, of their unused unit boundary capacities is at most G.

Let W be the mass carried by vacancy arcs on paths crossing the cut exactly once. The total vacancy capacity is mu*z. Unused vacancy capacity is at most H, and mass routed through multiple-crossing paths is at most 2J. Hence

    mu*z-W <= H+2J <= 2G.                                (4)

Every such single-crossing vacancy path starts at a retained even site in T, ends at a retained odd site in T, and crosses the cut only at its unique vacancy Z arc. All its L/Z arcs except the crossing stay on their respective sides. Distinct path weights together respect unit capacities at the source and sink, capacity mu on each Z edge, and the uniform site bound 1+4 lambda. For the short diffuse certificate this leaves at most 2K delta uncovered vacancy capacity. When lambda>0 the count of vacant mixed faces admitting no such short path is at most 2K delta/mu; divided by K(n-1)/2, this is at most delta/lambda. The same bound applies to the sum of fractional deficits of their routed capacities. Unlike an unbounded-reachability certificate, these are bounded-length approximate routings at fixed accuracy, robust to deleting a bounded family of good axes.

The theorem controls a finite-price dual, not the infinite-price max flow of sequential_coverage.md. In particular the factor mu is of order 1/n and the total mass bound grows with lambda. It gives no uniform estimate on the hard repair penalty or any contradiction to positive limiting surplus. The Hamming amplification obstruction remains applicable. The exact replay enumerates all square-free Q2/Q3 inputs and deterministic Q4/Q5 samples, checks literal row replacements in Q2/Q3, compares max flows to every independent crossing mask in dimensions <=4, checks restriction, alternating path decomposition, trimming, cut debt, vacancy routing and vertex load. The cofinal convex-separation argument is written mathematics, not a conclusion of the finite replay or a Lean certificate.

Exact connector-side output: {"schema":1,"graphs":{"2":15,"3":2902,"4":82,"5":50},"row_networks":37256,"restricted_networks":124776,"independent_cut_checks":4714956,"literal_replacements":139416,"cut_identity_checks":499104,"price_restriction_checks":124776,"flow_path_checks":164505,"short_path_checks":374328,"vacancy_routing_checks":499104,"vertex_load_checks":2670400,"weighted_avoidance_checks":124776,"positive_vacancy_flows":132}
