# Diameter-line conflict transport: sharper coarse labels and planar reachability

2026-12-12 UTC. Bounded research handoff for w57 generation 5, run
w57-erdos99-20261205, based on worker head 3c079c6c870f527d2c3779d6e40afbc4cd9272f1.
Written mathematical proof; no new Lean acceptance or independent human review.

## 1. Exact diameter-line bound

Let A be an original n-site planar one-separated configuration of diameter
D>0 with nonempty hull interior K=int(conv A), and Q a finite one-separated
subset of K. Use disjoint labels even when two positions coincide. Write
q=|Q|, s=n-q, B the bipartite conflict graph (edges iff distance <1), G
the original diameter graph, nu the maximum matching number of B,
Delta=q-nu, and U the unmatched original vertices for any chosen maximum
matching, so |U|=s+Delta. For a matched original b write q_b for its partner.
In the collapsed directed graph P on A, an arc a->b exists when a!=b and a
conflicts with q_b. No arc enters U.

Use the exact separator identity from ALTERNATING-TERMINAL-SEPARATORS.md:
lambda = min{|Z| : G[R_Z] has no edge}, where R_Z is reachable from
U minus Z in P-Z; the largest strict-diameter mixed independent set has
size n+Delta-lambda. In particular any GLOBAL optimizer has
lambda>=Delta+1 and s>=1. For any diameter-free W subset A put
F(W)={b outside W: some a in W has an arc a->b}. Deleting
(U minus W) union F(W) leaves R_Z in W, so
lambda <= |U minus W| + |F(W)|. This holds for any configuration, not
just an optimizer; the two terms count disjoint vertices.

Fix ANY original diameter chord xy, and let ell be its supporting line.
Let W+ be original sites other than x,y on one closed half-plane of ell,
and W- the remaining original sites other than x,y, on the other open
half-plane. Both W's are diameter-free. Proof: every diameter endpoint
is uniquely exposed in its diameter direction. Two diameter segments
with disjoint endpoints have alternating endpoints in the convex hull
boundary order. Otherwise their endpoints form a strict convex
quadrilateral in which those segments are opposite sides, but the sum
of the two diagonals is strictly larger than the sum of those sides
(by applying the triangle inequality at the diagonal intersection).
This contradicts maximal diameter D. Any diameter chord not using x,y
therefore crosses xy strictly. No third diameter endpoint lies on ell:
all points on ell lie on [x,y] by the distances to x and y, and an
interior point of that segment cannot be exposed.

Define Q_strip={q' in Q: dist(q',ell)<1}. If b is in either frontier,
there is a conflict path a--q_b--b whose original endpoints lie in
opposite closed half-planes. Both edges have length <1, so q_b is in
Q_strip (whichever half-plane contains q_b, its distance to an
original on the other side is >=dist(q_b,ell)). The two frontiers
can overlap only at x,y, because F(W) is outside W and W+,W-
partition A minus {x,y}. The partners q_b are distinct. Consequently
|F(W+)|+|F(W-)| <= |Q_strip| + |{x,y} minus U|.
Also |U minus W+|+|U minus W-|=|U|+|U intersect {x,y}|.
Summing the two separator bounds proves the unconditional inequality

    2 lambda <= |U| + |Q_strip| + 2.                     (1)

Thus every original global optimizer satisfies the substantially sharper
near-full matching bound, for EVERY Q, EVERY maximum matching and
EVERY original diameter line,

    |U| <= 2(s-1) + |Q_strip| + 2 = 2s + |Q_strip|,       (2)
    Delta <= s + |Q_strip|.                              (3)

For arbitrary A,Q with q<=n, the integer sufficient replacement
criterion Delta>=s+|Q_strip|+1 follows from (1): lambda<=Delta, hence
a one-separated n-point subset of A union Q with all distances <D
exists. It is not a claim that any particular Q meets the criterion.

An alternative data-sensitive inequality uses
Omega=(union_{a in W+} open B(a,1)) intersect
      (union_{b in W-} open B(b,1)).
Each frontier vertex not x,y has its partner in Omega; those partners
are counted at most once. Frontier endpoints contribute at most twice
per matched endpoint. Including the unmatched endpoint terms above gives

    2 lambda <= |U| + |Q intersect Omega| + 4.            (4)

For an optimizer this gives |U|<=2s+|Q intersect Omega|+2.
This second bound may beat (2) for an actual sparse crossing seam;
Omega is measurable and contained in the width-two strip. No claim
that its area is uniformly small in hypothetical optimizers.

## 2. Sharper global coarse phase labels

Projection of conv A onto ell is exactly [x,y] (length D), since the
distances to x,y are <=D. The strip intersection with K has area <=2D.
Fix ANY rotation of a unit triangular lattice, with cell area
c0=sqrt(3)/2. Use Q(t)=all lattice points in K at uniform phase t.
Translation averaging gives E|Q_strip(t)|=area(K intersect strip)/c0
<=2D/c0, and E q(t)=area(K)/c0. The boundaries are measurable and only
finitely many labels occur over the compact phase cell.

For a global optimizer every q(t)<=n-1. Oler's packing inequality
(used already in NEAR-FULL-CONFLICT-MATCHING.md) and the classical
perimeter bound give
E(s(t)-1)<=perimeter(conv A)/2<=pi D/2. From (2),

    E |U(t)| <= (pi+4/sqrt(3)) D+2.                       (5)

For D>=160 this is < (11/2)D, for example use pi<22/7,
sqrt(3)>173/100 (square both sides), and 2/D<=1/80.
It improves the earlier 60D coefficient by more than a factor of ten.
There is a phase admitting an injective assignment of all but fewer
than 5.5D original sites to distinct unit triangular-lattice sites at
distance STRICTLY below one, for every fixed rotation. The fraction
of phases with more than L D unmatched originals is at most 5.5/L
for D>=160. These are coarse labels, not small displacement or unit
vector preservation.

For the established >n/19 disjoint original nonunit edges, at most
5.5D of the edges lose an endpoint from such an assignment. All
remaining matched endpoints have label squared distances in
{1,3,4,7,9}, as proved in the preceding near-full note. This does NOT
transfer exact rationality or unit distance to the original sites.

A pointwise bound without phase averaging: for arbitrary Q the disjoint
open radius-1/2 disks at its strip points fit in a rectangle of sides
D+1 and 3, so |Q_strip|<=12(D+1)/pi. For an arbitrary unit triangular
lattice use instead its Voronoi cells (area c0, radius 1/sqrt(3))
to bound |Q_strip| <= (D+2/sqrt(3))(2+2/sqrt(3))/c0. Taking the minimum
of these valid bounds or evaluating actual strip counts is allowed.

## 3. Independent planar Hall-component restriction

The geometric conflict graph B embeds with straight edges in conv A.
For two edges a--q and b--r with distinct labels in each class, if they
meet at z then |a-b|+|q-r| <= |a-z|+|z-b|+|q-z|+|z-r|
= |a-q|+|b-r| <2, contradicting separation within both classes.
Edges sharing an endpoint cannot overlap in a segment (the two
opposite-class endpoints would then be on the same ray and at mutual
distance <1). No unrelated vertex lies on an edge by the same
separation. Coincident original/candidate positions form isolated
conflict pairs and can be represented separately. Thus there are no
crossings. Since Q lies strictly inside the hull, all original
diameter terminals are on its outer boundary.

Let R be the union of all original reachability sets from U in P.
Every candidate neighbor of R is matched: otherwise an alternating
path from an unmatched original to an unmatched candidate augments
the maximum matching. Its original match lies in R by definition.
Conversely every matched original in R has its matched candidate
as neighbor. Hence N_B(R) is exactly the set of matched partners
of R and |R|-|N_B(R)|=|U|. The embedded graph B[R,N_B(R)] is a union
of connected components, each containing a source, by lifting
directed paths.

For any s>=1, global optimality implies that the union of reaches
of any s sources contains an original diameter edge. Indeed delete
all other |U|-s=Delta sources; no arc enters a source, so the
remaining reaches are unchanged, and the separator inequality forbids
an edgeless reachable diameter graph. Thus each component containing
at least s sources contains both endpoints of some original diameter.

There cannot be two distinct such components. More generally TWO
vertex-disjoint connected subgraphs of the embedded conflict graph
cannot each contain both endpoints of an original diameter. The two
diameter segments with distinct endpoints cross, so their endpoints
alternate on the convex-hull boundary. A simple path in each connected
subgraph joins its own pair. Disjoint paths with alternating boundary
endpoints in a closed disk are impossible by the planar crosscut
theorem (push the finitely many intermediate boundary vertices
slightly into the interior, preserving disjointness). Thus:

    At most ONE reachable Hall component can have >=s unmatched sources.

In particular for q=n-1 (s=1), every unmatched original's reachable set
contains an original diameter edge; every pair of individual reaches
intersects, and the ENTIRE source-reachable Hall-deficient subgraph
is connected. To check the intersection assertion in original labels:
if two reaches are disjoint, their matched candidate sets are disjoint
as well, and the lifted connected subgraphs would be vertex-disjoint.
Each individual lifted reach also intersects the segment of ANY fixed
original diameter, by the same alternating-boundary argument or a
shared endpoint. No claim of a common vertex of all reaches is made.

This is a necessary nonlocal coupling condition for every actual
near-full candidate with q=n-1. A candidate whose reachable components
are all smaller than D, or have more than one source component, gives
a strict-diameter competitor (for s=1). For s>1 the weaker stated
component budget applies.

## 4. Scope and next step

Equations (1)-(5) use actual original diameter geometry and global
optimality, and (5) improves the preceding coarse correspondence
without any special original lattice or near-grid assumptions.
The planar condition restricts the topology of all near-full mixed
exchanges. The missing step is still converting many nonunit near
edges into a violating separator, small displacement field, or
diameter-shortening deformation. In particular 5.5D exceptional
labels may still include all diameter terminals, and the arithmetic
denominator exclusion does not follow from coarse matching.
Neither a complete unrestricted proof nor a new native replay is
claimed. The external packing inputs are the same as in the earlier
near-full note; the separator identity is its companion's written proof.
