# Exact counts for the cyclic marker construction

This review concerns the vertex labels and marker colors in the [reviewed worker source](https://github.com/tharunekam/math-work/tree/86e97afaa815bc502342499c8cc9bf9d2a58eb74/research/math-fleet/workers/w253/opg-exact-colorings/triangles). The reviewer contributed to the arithmetic part of W253 and independently checked these graph modules. The counts below verify the sharp threshold used by the construction and give further tests with two omitted directions. They do not change the submission.

Take odd positive L, three cyclic layers indexed by a = 0, 1, 2 and e additional vertices. A cyclic vertex (a,x) has label x−ah modulo L in direction h. Each additional vertex has its own separate label. An edge has marker h exactly when its distinct endpoints have the same h-label, provided h is among the chosen directions. The difference of two layer indices is a unit modulo odd L, so a cross-layer pair has precisely one such direction among all L. Within a single layer no two distinct vertices have equal labels.

## One direction and all directions

In a fixed direction, the cyclic vertices form L disjoint triples. A size-j vertex set misses that direction if it takes at most one vertex from each triple. Its count therefore equals the coefficient of x^j in (1+3x)^L (1+x)^e. The largest such sets have exactly L+e vertices, and there are 3^L of them, one for each choice of a vertex in every triple. This also proves that the strict size threshold in the submitted theorem is attained.

If all L directions are used, a subset omits all markers precisely when its cyclic vertices lie in a single layer. Subtracting overlaps from the choice of three possible layers gives the polynomial (3(1+x)^L−2)(1+x)^e. In particular exactly three size-(L+e) sets omit every marker.

## Two specified directions

Let h and g be distinct. Put t = gcd(L,|h−g|) and n = L/t. A size-(L+e) set omitting both includes every extra vertex, and chooses exactly one cyclic vertex of each h-label and of each g-label. View each cyclic vertex as an edge joining its h-label on the left to its g-label on the right. These maximum sets correspond exactly to perfect matchings. The neighbors of left label u are u, u+(h−g), u+2(h−g). The order of h−g is n, so the associated bipartite graph splits into t independent components on cosets, each with n vertices on each side.

Index a coset successively by adding h−g. After translating the right labels by one position, each left index can be sent to itself or either neighbor on the n-cycle. Here n is odd and at least three. A permutation with these allowed moves has fixed points and adjacent transpositions unless it contains a cycle of length at least three. Such a cycle must traverse the entire underlying cycle in one of the two directions, also when n=3. Thus the component has exactly two directed rotations plus one permutation for each matching of the ordinary n-cycle.

The n-cycle has Lucas(n) matchings, including the empty matching. For completeness, splitting on a chosen edge gives F(n+1) choices when it is absent and F(n−1) when it is present. Each path count follows by separating the first vertex according to whether it is matched to its neighbor. The resulting sum F(n+1)+F(n−1) is Lucas(n). An equivalent classical interpretation counts subsets of cyclic positions with no consecutive selections. [Charalambides, *Fibonacci Quarterly* 29 (1991), opening discussion](https://www.fq.math.ca/Scanned/29-4/charalambides.pdf).

Consequently the number of size-(L+e) subsets omitting h and g is **(Lucas(n)+2)^t**. For L=15 this gives 1,366, 2,197 and 7,776 for difference gcds 1, 3 and 5 respectively.

## Executable comparisons

Run `python direction_counts.py` with Python 3.10 or newer. The committed JSON records the result. A subset enumeration built individual edge markers from the source's labels, then computed the markers present on all 233,016 vertex subsets over L=1,3,5 and e=0,1,2. For every cardinality it compared the single-direction polynomial separately for each direction, and checked the all-direction polynomial as well.

A second calculation constructed the two-label bipartite graphs from the actual 3L vertices. It discovered connected components, then computed their perfect matching counts by exact column-subset dynamic programming. All 1,748 tested unordered direction pairs agreed with the two-direction count. These include every pair for each odd L from 3 through 19, together with all pairs having component length at most 19 at L=21,25,27,45,63. The finite checks corroborate the formulas. The source-bound stock Lean check remains the authority for the submitted proof as a whole.
