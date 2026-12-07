# Internal-colour clique packing and exact nonedge anchor defect

Written partial theorem, not a root proof or a Lean receipt. This uses the signed rook geometry and primitive quartic rectangles already in NearFullCrossGapRigidity.md and PositiveDifferenceGraph.md; those classifications are not new. The additional conclusions are an exact doubleton/anchor-defect formula and a uniform cross-colour star-forest (hence operator-norm) obstruction for any number of disjoint blocks. All arithmetic is in the integers.

## 1. Exact anchor collisions over a primitive nonedge

Let A be a finite integer B3 set (three summands with repetition allowed), D=(A-A) minus {0}, and t outside D union {0}. Put W(t)=D intersect (t-D), the common-neighbor set of 0 and t in the full signed difference graph. Let U be any subset of W(t), P any subset of A, p=|P|, and let e_P(U) count unordered distinct pairs {u,v} in U with u-v in D(P).

Then
    max_s r_(P+U)(s) <= 2,
    |P+U| = p|U| - e_P(U),
    sum_s r_(P+U)(s)^2 = p|U| + 2e_P(U),
    e_P(U) <= min(|U|, 2p).                              (1)

In particular the number of sums having exactly two representations equals e_P(U), independently of the size of the whole ambient row. If P and U are confined to intervals with diameters L and H, this gives the finite certificate
    p|U| - min(|U|,2p) <= L+H+1.
If every primitive record used to form U has both its positive and negative supports disjoint from P, the defect is zero.

Proof. B3 implies B2 by padding, so every nonzero signed gap has a unique ordered label (a,b) with value a-b. Two distinct such labels are adjacent in the full difference graph iff they share one of their same-role endpoints: if a-b-c+d=g-h and a!=c,b!=d, triple equality would require both a and d to equal g and neither b nor c to equal g, impossible. The converse follows by subtraction.

A primitive record for t is a pair of unordered two-multisets (M,N) with sum(M)-sum(N)=t. Their supports are disjoint since otherwise t is zero or an ordinary difference. Distinct records cannot share a positive vertex: cancel that vertex in the equality obtained by comparing the two records and use B3. Explicitly, after cancellation the leftover positive entry of the first record cannot occur in its own negative multiset, so it must equal the leftover positive entry of the second; then the two negative multisets agree. The negative case is symmetric. Each record contributes precisely its distinct signed gaps a-b with a in supp(M), b in supp(N): the complementary gap completes the sum to t. Conversely every w in W(t) comes from one such record. Thus W(t) is a disjoint union of rook rectangles of dimensions 1 or 2 in each coordinate. Each component is an isolated point, an edge or a four-cycle, and the maximum degree is two. This is the established primitive rectangle geometry.

If three different pairs (a_i,u_i) gave the same sum, their u_i would be distinct and every difference between them would be an ordinary P-gap; they would form a triangle in W(t). This is impossible. An unordered collision between two representations is equivalent to an unordered pair of points in U with difference in D(P), and for each such pair the two anchor labels are unique by B2. Since each multiplicity is at most two, the number of doubletons is e_P(U), which proves both identities. The graph has maximum degree two, giving e_P(U)<=|U|. For a rectangle with positive support size r and negative support size s, let r_P and s_P count its positive and negative support vertices in P. Its number of P-coloured edges is at most s choose(r_P,2)+r choose(s_P,2). This is at most r_P+s_P, since r,s<=2. The positive supports are disjoint across records, as are the negative supports, so the sum is at most 2p. If all used supports miss P this same formula gives zero. Finally P+U has at most L+H+1 possible integer values in its interval. QED.

These identities are valid for arbitrary vertex deletions and translated windows of W(t); no positive density hypothesis is used. They strengthen the naive maximum-degree bound by a collision defect bounded purely by the old anchor cardinality, and distinguish actual multiplicities from energy estimates.

### Exact arithmetic defect profile and stabilization over the infinite tail

Let s_A(z) be zero if z has no unordered two-multiset representation in A, one if that unique representation is repeated, and two if it has distinct terms. For every t outside D(A) union {0}, the full common-neighbor set has the exact defect profile
    e_P(W(t)) = sum_(a<b in P) [s_A(a+b-t)+s_A(a+b+t)].       (4)
For a finite A of cardinality n>=2, summing over ALL nonedge shifts gives
    sum_(t outside D(A) union {0}) e_P(W(t)) = 2 choose(p,2)(n-2)^2.  (5)

Indeed, every P-coloured rook edge in a primitive rectangle is uniquely horizontal or vertical. For fixed a<b in P, if the two-element positive support is {a,b}, its unique opposing pair multiset must sum to a+b-t, and gives one such edge per distinct negative support vertex. If the negative support is {a,b}, the same argument gives s_A(a+b+t). A represented pair is necessarily disjoint from {a,b}, since any common term makes t an ordinary difference or zero. This accounts for all edges without repetition. Conversely every opposite pair multiset disjoint from {a,b} gives a nonedge shift: if the difference of the two sums were a gap, comparison with that gap by B3 would force a common vertex (a disjoint positive and negative pair cannot be canceled by one additional term). A difference zero is ruled out by B2. For each fixed a,b the total support size over all two-multisets of the n-2 remaining vertices is (n-2)+2 choose(n-2,2)=(n-2)^2. Both orientations contribute, proving (5).

In a nonnegative infinite B3 set, with fixed finite old P, let H>=0 and R=2 max(P)+H (when P is empty all defects are zero). For every fixed nonedge shift |t|<=H, both possible opposing sums in (4) are <=R, so every contributing record lies entirely in A intersect [0,R]. In particular the full collision defect is finite and exactly stabilizes once the prefix contains that interval; no anchor doubleton can newly appear from any later primitive rectangle. For a finite nonnegative row the sum of defects in this window is bounded by 2 choose(p,2)(|A intersect [0,R]|-2)^2 when p>=2. For the infinite row the same bound follows by stabilization; if p<2 all defects are zero. This locates all exceptional anchor collisions at a fixed physical scale even if arbitrarily many remote shells share the same marked nonedge shifts. It is an exact arithmetic identity, not an estimate deduced from a continuum tangent. It does not force the late primitive gaps into a common short physical interval.

The expanded regression additionally checked (4) for 87,564 choices of P,t and (5) for the 50 full anchor rows P=A. All passed.

## 2. A colour-restricted exact star forest

Partition a subset of A into pairwise disjoint blocks A_i. Put D_i=(A_i-A_i) minus {0}. Consider the graph on arbitrary integer test points T with edges exactly when their difference belongs to the union of D_i; colour the edge i. **Mixed-endpoint gaps of A are deliberately NOT edges of this graph.** Signed gap uniqueness makes the colour unique. This restriction is essential: the full signed gap graph can contain a complete bipartite graph between two pieces of the same translate of A.

Every triangle in this internal-gap graph is monochromatic. Indeed its three cyclically oriented nonzero gaps sum to zero. Their three plus and three minus entries agree as multisets by B3, so the three directed endpoint arcs form a balanced directed graph. Three nonloop edges in a balanced directed graph constitute a directed three-cycle. Thus their endpoints lie in one block, since each edge has both endpoints in one block and the blocks are disjoint.

For each i choose any oriented translate K_i=z_i+epsilon_i A_i, epsilon_i in {-1,1}, and let C_i=K_i intersect T. For i!=j the intersection C_i intersect C_j contains at most one point, by signed gap uniqueness (also for opposite orientations). Remove points in more than one C_i when using all cliques simultaneously; for each pair it suffices to remove their intersection. Write C_i' for the retained clique. The following results also hold after arbitrary further deletions.

* An outside vertex has at most two neighbors in C_i' whenever it does not belong to the original K_i. If there are two or more, the edges to those neighbors all have colour i by monochromaticity of triangles.
* The cross adjacency graph between C_i' and C_j' is a disjoint union of isolated vertices, isolated edges and two-edge stars K_(1,2). If the original cliques share a retained test point before removing it, there are no cross edges between their remaining vertices.
* Consequently, with B_ij the rectangular zero-one cross adjacency matrix, 
      3 |E_ij| <= 2 (|C_i'|+|C_j'|),
      ||B_ij||_(2->2) <= sqrt(2).                       (2)
  This norm estimate applies to arbitrary real or complex coefficient vectors, not only unweighted incidence.

Proof of the first assertion: three neighbors of v in K_i, together with v, would give a four-clique in the full difference graph. Subtract one of the three neighbors. The two other old gaps share a same-role endpoint and have different opposite endpoints. A third gap adjacent to both must share that same role, by the rook equivalence above. Since the edges incident to v have colour i, its remaining label belongs to A_i, putting v in the very same oriented translate K_i. This contradicts being outside. The two-neighbor colour assertion follows from the monochromatic triangle. For cross edges after removing intersections, each retained vertex of one clique is outside the other original translate, as long as the ambient set T is common and all shared points have been removed. Thus both degrees are at most two. If an edge had degree two at both endpoints, the two-neighbor rule would force its colour to be both i and j. So every edge has at least one endpoint of degree one. This gives exactly the claimed star-forest components. If a shared point existed, any cross edge would form a mixed triangle with it and is impossible. The component edge-to-vertex ratio is at most 2/3, and each component matrix is zero or a row/column with one or two ones, with operator norm at most sqrt(2). These prove (2). QED.

For r cliques, let B be the adjacency matrix on their disjoint retained union, B_diag its block diagonal consisting of the complete internal cliques. By (2), for any coefficient blocks f_i,
    |<f,(B-B_diag)f>| <= sqrt(2) sum_(i!=j) ||f_i||_2 ||f_j||_2
                          <= sqrt(2)(r-1)||f||_2^2.
Thus the off-block norm is bounded independently of all individual clique sizes. This is a simultaneous multiscale operator obstruction, not an assertion about full mixed-endpoint gaps.

## 3. Marked recurrence consequence

Fix another block X disjoint from P. For each shift t let W_X(t)=D(X) intersect (t-D(X)). For shifts t in any one oriented translate of P, the sets W_X(t) are pairwise disjoint: if w belonged to W_X(t) and W_X(s) for distinct t,s, the triangle with vertices w,t,s would have two X-coloured edges and one P-coloured edge. In particular for arbitrary T contained in such a translate,
    sum_(t in T) |W_X(t)| <= |X|(|X|-1).                 (3)
For primitive t each pair-multiset representation contributes at least one distinct point to W_X(t), so (3) also bounds the sum of primitive representation counts. Weighted by arbitrary nonnegative weights on D(X), the identical argument bounds the sum of corresponding weighted codegrees by the total gap weight. For a fixed-defect matrix of shifts t=u-v+d with u,v in disjoint old classes, every fixed row or column of shifts is an oriented translate of an old class. Hence a given X-gap occurs in at most one column per row and one row per column: the incidence of that gap is a partial matching. No uniform bound on the number of rows or columns follows from this alone.

This is a genuine exact restriction on simultaneous marked recurrence from different blocks, but still of critical order. At H~p^3 and |X|~p, both sides of (3) may be order p^2 for a clique of p shifts with codegrees order p. Neither (1) nor (2) forces the necessary short-gap mass in the general irregular case. We do not claim a general clique-cover theorem for dense shift sets, or a contradiction for unrestricted cubic growth. The existing stationary-tangent and Sidon countermodels still rule out purely coarse estimates.

## Verification and comparison

The independently executed deterministic script verify_gap_graph_clique_geometry.py checks 50 exact B3 rows (including the depth-15 witness), 2,618 adjacent and 29,188 nonadjacent common neighborhoods, 48,296 primitive rectangle records of all four possible dimensions, 87,564 exact anchor energy/doubleton checks, 6,000 cross-clique configurations with arbitrary deletions and up to three colours, 742 cross edges including 207 degree-two stars, and 1,251 cross-colour common-neighborhood disjointness checks. All assertions pass. The first exploratory test deliberately using the full gap graph exposed the false unrestricted star assertion (e.g. two pieces of a translate of [0,1,4,13]); the theorem and regression require internal colours and do not include that false claim.

Compared latest worker STATE, PositiveDifferenceGraph, DifferenceGraph.lean, NearFullCrossGapRigidity, MarkedShellRecurrence, FixedDefectGapMatrices, SharpRainbowPairCodegrees, RankLossPrefixGraft, ResidueProfileGraft, StationaryTangents and SidonCountermodel. Primitive rectangle geometry and clique reconstruction are established; only the additional exact anchor-defect identities and internal-colour star-forest/spectral constraints are advanced here. Broader inventory comparison is not exhaustive. No finite depth enumeration rerun; no upstream proof filed.
