# An exact even factor throughout the upper affine interval

For each odd prime power q and each integer 0 ≤ r ≤ q+1, there is a simple
(q−1)-regular graph on q²+r vertices with no four-cycle. The construction
only uses field arithmetic and explicit matching operations.

W103's [affine interval argument](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/INTERVAL.md)
supplies the host graph and its common-neighbor bound. The construction below
chooses a spanning subgraph with *equal* degree q−1 at every vertex.

## The affine host

Use q columns indexed by x in the field F of order q. Column x has vertices
(x,y) for y in F. Begin with all edges between distinct columns x,u satisfying
y+v=xu. Each pair of columns supports a perfect matching and every vertex
has degree q−1.

The permitted additional old edges are the edges within a column b between a
point (b,z) and its distinct reflection (b,b²−z). We may also introduce one
center for each of several columns and connect it to any subset of that
column. Finally we may add one pole connected to any subset of the centers.
Every graph obtained by selecting edges of this host is four-cycle-free.
Indeed, two old points in different columns have at most one common old
neighbor, as subtracting the two incidence equations determines its first
coordinate and then its second. They have no common center. Two distinct old
points in one column have no common old neighbor and at most one common
center. An old point has at most one neighbor in any given old column and
can therefore share at most one neighbor with a center. Two centers have
disjoint old neighborhoods and can share only the pole. A pole and an old
point can share only the center of that point's column. A pole and a center
have disjoint neighborhoods. These statements cover all pairs.

## The exact factor

For r ≤ q, select r columns to receive centers. Given two selected columns,
remove q−1 edges of their perfect cross-matching, retaining any one edge.
Connect all q−1 affected points on each side to their respective centers.
Each affected old point loses and gains one edge, and both centers have
degree q−1. Pair all selected columns when r is even.

For odd r < q, apply this rule to r−1 selected columns. Write a for the
remaining selected column and b for any unselected column. In b the
reflection z ↦ b²−z has one fixed point z₀=b²/2. Keep the unique a–b
matching edge incident to (b,z₀) and remove the others. Attach each affected
point in a to its center. In b insert the (q−1)/2 reflection edges on its
affected points. Every old point retains degree q−1 and the new center has
the required degree.

For r=q, pair q−3 columns and write a,b,c for the last three. Following
their cross-matchings from a to b to c and back to a sends the initial label
y to t−y, with t=ab−bc+ca. This involution has one fixed point and
(q−1)/2 pairs. Thus the three cross-matchings form one triangle and
(q−1)/2 disjoint six-cycles. Keep the triangle intact. On each six-cycle
remove an alternating perfect matching. Exactly q−1 affected points in each
of the three columns can now be joined to their centers.

For r=q+1 use all q centers and a pole. Reserve three columns a,b,c. In each
pair of the other q−3 columns, remove q−2 cross-matching edges and attach the
affected points to their centers. In a,b,c use the six-cycle rule above but
retain one of the chosen a–b edges. Such an edge occurs in each alternating
matching on each six-cycle, and q≥3 gives at least one six-cycle. This leaves
q−2 affected points in each of a,b and q−1 in c. Attach each affected point
to its own center, and connect the pole to every center except the center of
c. The pole then has degree q−1, each of its neighbors has q−2 old neighbors
and one pole neighbor, and the last center has q−1 old neighbors. Every old
point has its original degree. This completes the construction.

## Orders in the registered square band

Every finite simple graph of even degree 2d has a spanning factor of each
even degree between 0 and 2d. Orient an Euler tour of each component and
put each directed edge into the bipartite graph of tails and heads. This
graph is d-regular, so Hall's theorem gives a perfect matching for d>0.
Successively removing perfect matchings gives d directed spanning
2-factors after identifying the two copies of each vertex. Each edge was
oriented once and the original graph was simple. Hence the resulting
undirected factors are simple and edge-disjoint. The degree-zero case uses
the graph with no edges.

Fix c and K in the registered missing-order statement. For arbitrarily
large odd primes q, take s=c+1 when c is even and s=c+2 when c is odd.
Then k=q−s is even and can exceed K. The q+2 consecutive orders q² through
q²+q+1 all satisfy (k+c+1)² ≤ N < (k+c+3)². The explicit graph and even
factor argument give a k-regular four-cycle-free graph at each one.
In particular, for c=0 the affine construction has exactly the requested
degree without degree descent. The existential missing-order statement can
still select a different degree or an order outside this interval.

## Reproducible finite checks

The generator implements prime fields. Its independent verifier accepts an
ordinary edge list and checks all endpoints, simplicity, all degrees, and
uniqueness of a common neighbor for every unordered pair of vertices. The
recorded edge-list SHA-256 uses lexicographically sorted edges encoded by
ASCII lines of the form `u v\n`. The command below reproduces all 114 rows.

```sh
python square_band_graph.py 3 5 7 11 13 17 19 23 > certificates.json
PYTHONDONTWRITEBYTECODE=1 python verify_certificates.py
sha256sum square_band_graph.py certificates.json
```

Generator SHA-256: `5f3ac150ad8061006562093c96fdd808dabc5d2a056cbdffbb0269bf7a33c533`.
Certificate SHA-256: `39a868f6597b227ade8ad7ca53ee6509bdc2850350b055713c389834cd02a508`.
The second verifier builds bitset neighborhoods from the ordinary edge list
and counts four-cycles via one half of the sum, over unordered vertex pairs,
of the number of unordered pairs of their common neighbors. Its controls
recover exactly one cycle in a four-cycle and detect two degree values in a
four-vertex path. Its output was
`PASS: 114 exact graph orders; 2 sensitivity controls; 0 four-cycles`.
The general argument above is a paper proof. The executable checks certify
the listed finite graphs.
