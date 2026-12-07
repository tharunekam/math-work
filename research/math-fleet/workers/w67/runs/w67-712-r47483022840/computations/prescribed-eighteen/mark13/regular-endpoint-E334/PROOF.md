# Every 484-edge, codegree-13 family has a nested 404-edge and 334-edge marked deletion chain

Let H be a tetrahedron-free triple system with 484 edges on 18 vertices. Fix a pair a,b of codegree 13. Among the other sixteen vertices let N consist of its thirteen neighbours and O the other three vertices. Let K be the restriction to these sixteen vertices and let q=|K|. A pair of vertices in N occurs in at most one of the two graph links at a,b. For i in N and z in O a double spoke means that both aiz and biz are edges. A blank pair means that neither one-root triple is present.

## Finite prerequisites

Use the marked bounds P(17,12)≤404, P(17,13)≤402, P(16,11)≤334, P(16,12)≤332, and P(16,13)≤329, and the ordinary bounds M15≤275 and M16≤335. The complete 958-family ordinary top layer at sixteen points has maximum pair codegree 10. Tree 02c69e84a9abf5ea3fa37931f6496d43a06f3c71 excludes an eighteen-point extension at 484 and codegree 13 of every one of these 335-edge cores, so q≤334. All numerical prerequisites here are finite. The inference below introduces no further exhaustive hypergraph search.

## Signed pair counts

Write p_i=m_i+e_i for the degree of i in H. Deleting i and applying the seventeen-point bounds gives m_i=80 for i∈N and m_i=82 for i∈O, with e_i≥0. The sum of the sixteen unmarked degrees equals 2·484+q−13. Hence S=Σe_i=q−331 belongs to {0,1,2,3}. Write μ_i for the degree of i in K and λ_ij=codegree_H(i,j)−e_i−e_j for two unmarked vertices.

Deleting i,j leaves 484−m_i−m_j+λ_ij edges. The cap on λ is 10 for a common–common or common–outside pair, and 9 for an outside–outside pair. A common pair with λ_ij=10 therefore leaves exactly 334 edges with the original marked pair of codegree 11. This sixteen-point deletion is ordinary saturated, since adding any missing triple would give a 335-edge family still having a pair of codegree at least 11.

Across the 120 old pairs, the ordinary full codegree sum is 3q+(471−q)=2q+471. The first summand counts triples in K and the second counts the one-root triples. The signed sum is consequently 1133−13S. If there are k common pairs with λ=10, all other common pairs have λ≤9, so the signed sum is at most 78·9+k+39·10+3·9=1119+k. This proves k≥14−13S and handles S=0,1.

Call a common vertex regular when e_i=0. For S=0,1 there is at most one exceptional common vertex, so every tight common pair already has a regular endpoint. For the remaining cases suppose there is no tight common pair with a regular endpoint. Entries on pairs of exceptional common vertices may equal 10. For a regular i the signed row over the other fifteen old vertices sums to 79+μ_i−S. Indeed the full row sums to 2p_i. Removing its two root entries subtracts p_i−μ_i+1, since the edge abi occurs twice there. Subtracting the other old excesses costs S. With all common-pair entries in this regular row at most 9 its sum is at most 12·9+3·10=138. Also μ_i≥61 because the root triples through i number at most 1+12+6=19. Hence 61≤μ_i≤59+S.

## The case S=2

Every regular i has μ_i=61, so every one of its common–common pairs is occupied by one root colour and it has all three double spokes. At least eleven common vertices are regular. For any outsider z, an old triple zij on two such vertices is impossible. Its occupied root colour on ij and both double spokes would complete a tetrahedron. Consequently μ_z≤binom(15,2)−binom(11,2)=50. Deleting z in K gives μ_z≥333−275=58, a contradiction.

## The case S=3

Let r≥10 be the number of regular common vertices. A regular i has μ_i=61 or 62. When μ_i=61 all the above root positions are filled, and its signed row has total deficit one from the entrywise ceilings 9 on common pairs and 10 on outside pairs. When μ_i=62 its signed row has zero deficit and its root positions omit exactly one edge from the maximum 19. Thus it either has one incident blank common pair and three double spokes, or one single spoke at one outsider, two double spokes and no incident blank common pair.

For z∈O let t_z count all of its double spokes to N. We have t_z≤8−e_z. If z has no regular double neighbour then t_z≤13−r≤3, which suffices. Otherwise take a regular double neighbour i. If μ_i=61 then the old codegree of i,z is at least 7+e_z, since the signed mixed entry is at least 9 and two root edges must be removed. All the other t_z−1 double neighbours are forbidden third points in K on iz. Thus 7+e_z≤15−t_z. If μ_i=62 then this old codegree is exactly 8+e_z, and at most one of those other double neighbours is spared by a blank common pair at i. Hence 8+e_z≤16−t_z. In both cases the bound follows.

Because r≥10, every outsider has some regular vertex with a single spoke to it. Such a vertex has μ_i=62, no incident blank common pair and double spokes at the other two outsiders. For each z choose one regular vertex whose single spoke lies at a different outsider. Its old iz-codegree is exactly 8+e_z and none of the other t_z−1 double neighbours can occur. This sharpens the bound to t_z≤7−e_z for all three z.

Each regular has at least two double spokes. Therefore 2r≤Σt_z≤21−Σ_{z∈O}e_z. Hence r=10, and the three exceptional common vertices each have excess one. Every outsider has excess zero. Write n_z for the number of regular vertices with a single spoke at z. Since r−n_z≤t_z≤7, every n_z≥3. Their sum is 9 or 10 because a regular vertex has at most one single spoke.

If t_z=7 and a regular i has its single spoke somewhere else, it is double at z, has no incident blank common pair, and its old iz-codegree is exactly eight. Having forbidden the other six double neighbours, just eight of the fourteen old points remain eligible. All eight must occur. In particular both other outsiders w satisfy izw∈K.

If Σn_z=10, the distribution is (4,3,3). Each of the last two outsiders z,w has seven regular double neighbours, so its t is exactly seven. Every one of the ten single-spoke regular vertices is double to at least one of z,w, forcing all ten old triples izw by the preceding equality. This contradicts the full outside-pair codegree cap 9.

If Σn_z=9, then each outsider has t_z=7. For every outsider pair all nine single-spoke regular vertices give old triples on that pair, filling its full codegree cap. The tenth regular vertex X therefore belongs to no old triple Xzw with two outsiders. It has a double spoke to every outsider. For any fixed z, six of the other twelve common vertices are also double at z, and six are not. If μ_X=61 none of those six other doubles can occur on the old Xz-pair, so its old codegree is at most six, against its lower bound seven. If μ_X=62 at most one of the six other doubles can occur, so its old codegree is at most seven, against its exact value eight. Both alternatives are excluded.

Thus all four core sizes force a tight common pair with a regular endpoint. Deleting its regular endpoint first removes exactly 80 edges and leaves a 404-edge seventeen-point family with the distinguished pair at codegree 12. This is itself ordinary saturated, since any new triple would produce 405 edges and a pair of codegree at least 12, whereas every ordinary 405-edge seventeen-point family has maximum pair codegree eleven. Removing the other endpoint then leaves the stated 334-edge sixteen-point family. In particular the latter family must admit a single-vertex extension with exactly 70 new edges, including the triple on the distinguished pair. The marked sixteen-point extremal family is an induced subgraph of the hypothesized eighteen-point family, so any classification of its extensions can use actual edges and the saturated marked sixteen-point condition.
