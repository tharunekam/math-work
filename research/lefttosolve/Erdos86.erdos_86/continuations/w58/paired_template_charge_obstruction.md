# Sharp linear charge obstruction even for a paired, covered template

Written mathematics with exact finite replay; not a kernel theorem. This addresses whether the allocated vacancy-charge envelope can achieve o(n) uniform charges solely by choosing a good global deletion law.

Let m=n-1>=2, K=2^m. Take identical horizontal layers H on Q_m: retain an edge iff its lower numerical endpoint has even Hamming weight. Every geometric horizontal square has exactly two adjacent retained sides (the bottom pair or the top pair), and every direction occupies exactly half its possible edges. Thus L=H, |L|=mK/4, Z is its complement. Any crossing set T independent in L gives a square-free Q_n graph. Taking one parity for T gives a covered graph of density exactly one half; alternatively take a maximum independent T0 in L to make the input unpriced row-optimal even among arbitrary horizontal-only repairs. Indeed for any T, dropping one endpoint per edge of D=L[T] gives an independent set of size at least |T|-|D|, and the raw repair gain is |T|-|D|-|T0|<=0.

The latter graph has density tending to one half as well. L decomposes into the inclusion graphs joining Hamming levels 2a and 2a+1 and a possible isolated top level. Each nontrivial component-level bipartite graph is biregular and has a matching saturating its smaller side (Hall, by counting degrees); its independence number is the larger level size by König. The total unmatched count is at most the total variation of binomial coefficients plus the isolated level, O(binomial(m,floor(m/2)))=O(K/sqrt(m)). Thus alpha(L)=K/2+O(K/sqrt(m)). These are not asserted to be global or priced optimizers.

## Exact optimal horizontal vacancy for every conflict subset

Let D be ANY subset of L (in a legal crossing repair D=L[T]). Color each edge of D by its deleted layer b=0,1; write d_b(x) for the corresponding incident counts, d(x)=d_0(x)+d_1(x). Each wedge of L at a vertex is the unique adjacent retained pair of a horizontal square. Both layers contain the identical pair. That square contributes one new horizontal vacancy exactly when both edges are in D and have the same color. There are no singleton, opposite-pair or triple vulnerabilities. Consequently the literal horizontal vacancy count is

    H(D,labels) = sum_x (choose(d_0(x),2)+choose(d_1(x),2)).

At every vertex the smallest integer contribution is choose(floor(d/2),2)+choose(ceil(d/2),2), by discrete convexity. These minima can be attained SIMULTANEOUSLY. Pair incident D edges arbitrarily at each vertex, leaving one unpaired when the degree is odd. The auxiliary graph on D edges with these pairs as adjacencies has degree at most two. A cycle in it traces a closed walk in the original bipartite site graph: the two pair adjacencies of each edge use its opposite endpoints. Every such cycle is even. Alternately 2-color each path or cycle (isolated edges arbitrary). Paired incident edges now have opposite colors, so |d_0(x)-d_1(x)|<=1 at each vertex.

Therefore for every D,

    H_min(D) = (sum_x d(x)^2 - 2 sum_x d(x) + #odd-degree vertices of D)/4.

This exact optimum is constructive in time linear in the incidence list. It does not presume the crossing mask is optimal, nor that the same label assignment attains the formula for every D.

## Sharp obstruction to uniform allocated capacities

Put D=L (all crossing sites installed). Since each horizontal face corresponds to one wedge,

    sum_x choose(d(x),2)=m(m-1)K/8,   sum_x d(x)=mK/2.
    H_min(L)=m(m-3)K/16 + o_L/4,

where o_L is the number of odd-degree vertices of L. For ANY law on global deletion labels, the total allocated charge equals the expected total horizontal vacancy on D=L. If w_l<=u for every L edge, necessarily

    u >= H_min(L)/|L| = (m-3)/4 + o_L/(mK).

Conversely use independent fair global axis parity phases as in priced_correlated_deletion.md. Each projected adjacent pair is monochromatic with probability 1/2, counting both layers together, and assign half its expected charge to each member. Every L edge belongs to m-1 geometric faces, each of which has exactly one other retained adjacent edge. Hence w_l=(m-1)/4 for all l. The minimum achievable uniform ceiling over all deletion laws and allocations lies between these two bounds; divided by m it tends to 1/4. At fixed normalized vacancy price lambda>0, mu=4lambda/m, the optimal worst-case arc capacity tends to 1+lambda, not to one.

The conclusion persists for inputs with no initial vacancies (parity crossing mask), and also for unpriced row-optimal inputs (maximum independent crossing mask, not necessarily covered). It rules out an argument based only on uniformly forcing o(n) charge ceilings over all L arcs, even on these elementary half-density limiting graphs. It does NOT force substantial flow through large-charge arcs, nor imply a lower bound on the hard coverage penalty or on the vacancy of global extremizers. Subset-adaptive and load-sensitive bounds remain open.

## Replay

The replay verifies every geometric face of the templates in site dimensions 2–6, the exact uniform incidence charge, the closed full-set formula, balanced coloring and literal repair identities. It exhausts all D subsets in site dimensions 2–3 and all induced crossing masks in those dimensions, samples larger dimensions, and independently enumerates deletion assignments for bounded-size cases. The proof of the arbitrary-dimensional optimum is the pairing argument above, not extrapolation from the replay.

Exact output: {"schema":1,"dimensions":[{"m":2,"K":4,"edges":2,"full_min":0,"odd_vertices":2,"uniform_quarter_load":1},{"m":3,"K":8,"edges":6,"full_min":2,"odd_vertices":8,"uniform_quarter_load":2},{"m":4,"K":16,"edges":16,"full_min":6,"odd_vertices":8,"uniform_quarter_load":3},{"m":5,"K":32,"edges":40,"full_min":28,"odd_vertices":32,"uniform_quarter_load":4},{"m":6,"K":64,"edges":96,"full_min":80,"odd_vertices":32,"uniform_quarter_load":5}],"subsets":3417,"balanced_colourings":3417,"lower_bounds":3417,"exhaustive_label_minima":377,"literal_repairs":1813,"uniform_charge_checks":160}. No new kernel certificate or unrestricted root proof.
