# Sparse empty squares can have a macroscopic one-direction repair cost

This is a new obstruction to the proposed sequential-coverage route, not a counterexample to Erdős 86. There are square-free graphs of density tending to one half from above, with a vanishing fraction of empty squares, whose crossing set is already optimal for a particular direction i, yet forcing coverage in i alone loses asymptotically half of all its crossing sites. Both frozen facets are covered. In fact all the empty squares are in the same pair of directions.

## Construction

Let r >= 2, m=2^r-1, q=2^m, n=m+2, and write the ambient cube as Q_m times two bits j,i. Let P be the binary Hamming code in Q_m with all nonzero r-bit columns, and c=|P|=q/(m+1). The radius-one stars of its centers partition Q_m. Distinct centers have distance at least three.

Use the odd signing on Q_m from odd_hamming.md: the sign of the edge in direction d (zero based) at x is (-1) to the power sum of bits strictly before d. Every square has sign product -1. Switch by vertex phases, taking phase +1 at every center and choosing the phase of each leaf so its center edge becomes positive. This is consistent because the stars partition the vertex set. Write A for the positive edge graph and B for the negative edge graph augmented by all star edges. Both A and B meet every square and are square-free. Indeed a square without a center has no star edge, so A and B have complementary odd occupancies. A square with a center has exactly two star edges, both positive, and the other two signs are opposite by the negative product. Thus both A and B have three retained edges in it.

On each j-layer put A when i=0 and B when i=1. For the j-edges at noncenters x, retain exactly the copy with i equal to the parity of x. Retain neither j-edge at a center. For the i-edges retain both j-copies at every noncenter, neither at a center.

Each frozen i-facet is covered and square-free: its Q_m faces were just checked. For a mixed j,d face in a frozen i-facet, the two x-endpoints have opposite parities, so at most one of its j-edges is present. If neither endpoint is a center, exactly one is present. If one is a center, both horizontal copies are present. Distinct centers cannot be adjacent. This proves coverage and excludes a full face.

In the site cube Q_(m+1) for i, the graph L of double retained horizontal edges is precisely the disjoint union of the two radius-one stars at each codeword, one per j-layer. The graph Z of double absent horizontal edges consists precisely of the c center-to-center j-rungs. The crossing set T is all leaves. It is independent in L, so no full mixed i-face exists. Every mixed i-face with a horizontal copy retained is covered, while every rung of Z has neither crossing endpoint. Thus the **only** empty geometric faces are the c faces in directions i,j based at codewords.

There are (m+3)q+(2m-3)c retained edges: the Q_m edges in both i-facets and both j-layers contribute mq+2mc; the j-edges contribute q-c and the i-edges 2(q-c). The ambient edge count is 2(m+2)q. Hence the density is

    1/2 + (3m-2)/(2(m+1)(m+2)).

The fraction of empty geometric faces is 1/[(m+1) binom(m+2,2)], of order n^(-3). The rooted empty-square count is 8c.

## Exact cost in the bad direction i

The unrestricted matching number of L is 2c: choose one edge per star, and the 2c centers cover all L edges. Accordingly T is a maximum independent crossing set, of size 2q-2c.

Orient L from even to odd sites and Z from odd to even sites, and use the reachability graph R of sequential_coverage.md. Each pair of stars has an even center u and an odd center v with v -> u a Z arc. The m even leaves of v reach all m odd leaves of u by the path leaf -> v -> u -> leaf. Match u to its first leaf, the first leaf of v to v, and the other m-1 leaves of v bijectively to the other leaves of u. This is a perfect matching of the reachability graph on the 2(m+1) sites of the block. Blocks partition the site cube; combining these matchings gives nu(R)=q, the absolute bipartite upper bound. One parity class is an independent crossing set in L and meets Z, so the best covered crossing count is exactly q. The unavoidable penalty is

    nu(R)-nu(L) = q-2c = (m-1)c.

In units of all 2q crossing sites this tends to 1/2. In units of initially empty i-faces the penalty is m-1, so no constant factor bound on penalty by the current mixed-empty count holds, even for above-half, sparse-empty, coordinate-optimal graphs with covered frozen facets. In particular o(2^(n-1)) initially empty mixed faces alone does not imply o(2^(n-1)) penalty.

This example is deliberately not a global optimizer: the alternative direction j gives an improving move. At each center add its j-edge in the i-facet equal to the center's parity. Every adjacent noncenter chooses the other i-facet; hence no full j,d square is created. The i,j square at the center has neither i-edge, so adding the j-edge cannot complete it. This adds exactly c edges, eliminates all empties, and leaves square-freeness intact. Consequently the obstruction is to *arbitrary* direction choice, not to the existence of a good sweep order or to a theorem genuinely specific to global maximizers. The original cofinal sparse witness obligation remains open.

## Residual cut characterization for arbitrary coordinate-optimal crossings

For a fixed pair L,Z of site graphs, let M be a maximum matching of L, T a maximum independent set of L, and S=(T intersect U) union (V minus T), where U,V are the even and odd sides. The complement of T is a minimum vertex cover, and each M edge meets it exactly once: the cover has |M| vertices, the matching edges are disjoint, and every matching edge meets the cover. All unmatched vertices therefore belong to T.

For a D-closed set S' (D consists of the directed L and Z arcs), the loss from |T| to the repaired crossing count is exactly the sum of:
- unmatched even vertices outside S';
- unmatched odd vertices inside S';
- matching edges uv of M with u outside S' and v inside S'.

This follows by partitioning the vertices into unmatched sites and matched pairs. Each matched pair contributes exactly one crossing before repair; its two endpoints cannot both be crossings after repair because uv belongs to L. It contributes zero precisely in the stated split case. An unmatched vertex contributes one before repair, and zero precisely in the stated side-dependent case.

Consequently the matching penalty equals the minimum cut in the following residual network: infinite-capacity D arcs, unit source arcs to unmatched even sites, unit sink arcs from unmatched odd sites, and unit reverse arcs v -> u for matching edges. All finite cuts correspond to D-closed sets, and their exact capacity is the displayed loss. Here infinity can be replaced by any integer greater than the total number of sites. Every path from source to sink must traverse a currently empty mixed Z arc (the only D arcs from S to its complement; reverse matching arcs lie within one side of S). Such arcs have infinite capacity, however, so merely counting them cannot control flow. The Hamming construction shows that one such arc may transport linearly many units. This identifies the precise missing capacity bound needed for the proposed sweep argument.

## Replay

Run python3 -B repair_amplification.py 2 3 4 and compare with repair_amplification.json. The checker constructs actual labeled cube edges, counts every face, extracts L and Z from the actual frozen facets, verifies the explicit matching paths and endpoint disjointness, and checks the improving alternative j move. The proof above is dimension-uniform; the finite replay checks dimensions 5, 9 and 17 only. No new Lean theorem or root checker verdict is claimed.
