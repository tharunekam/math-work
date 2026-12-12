# Alternating terminal separators for simultaneous original-site/lattice exchanges

2026-12-12 UTC; w57, generation 5, run w57-erdos99-20261205.
Written mathematics. No Lean acceptance or independent human review claimed.
This is an exact joint optimization of the diameter-cover choice and mixed
replacement, not a new optimizer theorem or the unrestricted Erdős 99 proof.
It uses actual global optimality, not merely local saturation or almost-unit
triangles. The fixed-cover phase sweep and residual-cover exchange are earlier
inputs; the new result eliminates the need to choose the cover first.

## 1. Exact mixed replacement and the terminal-cover rank

Let A be an original globally diameter-optimal one-separated n-point set,
n>=2, with D=diam A and nonempty interior of K=conv A. Let Q be ANY finite
one-separated set in int K, e.g. all sites of a translated rotated unit
triangular lattice lying strictly inside K. Regard the labels of A and Q as
disjoint even if positions coincide. Put q=|Q|. Define the bipartite conflict
graph B on A,Q by an edge iff the corresponding distance is strictly <1.
Define G on A by an edge iff the distance is D. Every Q point is strictly
less than D from every point of K, since otherwise extending the segment
slightly into K at its interior endpoint contradicts diam K=D.

For T subset A let nu(T) be maximum matching size in B[T,Q]; write
nu=nu(A), Delta=q-nu>=0. For H subset A set

    rho(H) = |H| + nu(A\H) - nu.

By Konig's theorem the maximum mixed independent set after forbidding H
has size n+Delta-rho(H). The same formula allows overlaps of labels'
positions because a coincident pair is a conflict edge. Let

    lambda = min {rho(H): H is a vertex cover of G}.

Then the maximum number of one-separated sites obtainable from A union Q
with ALL pair distances strictly below D is EXACTLY n+Delta-lambda.
Indeed each such set has original complement a vertex cover of G, and
conversely any independent set of B[A\H,Q] for a cover H has strict
diameter slack. Selecting n sites and shrinking by their minimum distance
if necessary would contradict global optimality. Thus necessarily

    lambda >= Delta+1.                                      (1)

The function rho is the rank of the dual of the transversal matroid on A
defined by B: the primal rank on T is nu(T). The subsequent proof needs no
matroid theorem. In particular rho(H) is the maximum number of H sites
that can be left unmatched by a MAXIMUM matching of B. To see this, at
most nu(A\H) vertices outside H can be matched, so at least
nu-nu(A\H) H vertices must be matched. Start with a maximum matching
on A\H and extend it to a maximum matching of B by augmenting paths;
already matched A vertices stay matched. This attains equality.

## 2. Exact directed separator reformulation

Fix ANY maximum matching M. Let U be its unmatched A vertices. For each
matched original site b let q_b be its matched Q site. Form a directed
graph P on A alone, with arc a->b iff a!=b, b is matched and a conflicts
with q_b. In particular no arc enters U. Each arc has geometric length
|a-b|<2, by triangle inequality. A directed path from U lifts to an
alternating path in B: a->q_b->b, with the first edge nonmatching and
the second matching. Paths of length zero are allowed.

Claim: rho(H) equals the maximum number of pairwise vertex-disjoint
directed paths from U to H in P. Flipping the lifted alternating paths
in a maximum matching leaves their terminal H vertices unmatched and
preserves cardinality (zero-length paths leave their source unmatched).
Conversely take a maximum matching M' attaining rho(H) unmatched vertices
in H as above. In M symmetric difference M', a path with unequal counts
of the two matchings would augment one of them, impossible. Thus every
nontrivial path component has equal counts and endpoints on the same
bipartition side. Each H vertex unmatched in M' but matched in M is the
end of an alternating path starting at a vertex of A unmatched in M.
Common unmatched H vertices use length-zero paths. Distinct components
give vertex-disjoint paths in P. This proves the claim.

For Z subset A, define R_Z as the vertices reachable from U\Z in P-Z.
Write tau(J) for minimum vertex cover size of any undirected graph J.
The following two exact identities eliminate the cover choice:

    lambda = min_{Z subset A} ( |Z| + tau(G[R_Z]) )
           = min { |Z| : G[R_Z] has no edge }.                 (2)

For the first inequality direction, take any Z and minimum cover C
of G[R_Z]. H=(A\R_Z) union C covers G. Every directed U-H path either
hits Z or ends at a member of C; at most |Z|+|C| vertex-disjoint paths
are possible. Hence rho(H)<=|Z|+|C|. For the other direction, choose
a minimum-rank cover H. The vertex version of the directed max-flow
min-cut theorem, permitting deletion of endpoints and including zero
length paths, gives a set Z of size rho(H) separating U from H.
For completeness split each vertex into input and output joined by
a capacity-one arc; original directed arcs and super-source and
super-sink arcs have capacity >n. Integral max flow counts the
disjoint paths above and a minimum cut consists of internal arcs.
Then R_Z is disjoint from H and G[R_Z] has no edge, proving both
equalities.

Consequently every original optimizer satisfies the stronger
localized necessary inequality, for EVERY Z,

    |Z| + tau(G[R_Z]) >= Delta+1.                             (3)

For Z empty this improves the crude Delta<tau(G) by replacing G
with its reachable induced subgraph. For nonempty Z it can detect
shared alternating-path bottlenecks even if the empty-Z test passes.
The equalities hold for arbitrary B and G as finite graphs; their
geometric interpretation uses interior insertion and one-separation.

## 3. Geometric consequences for near-full candidate packings

Every vertex of B has degree at most five. Indeed two distinct
one-separated sites strictly within the unit disk about another point
must subtend angle strictly greater than pi/3: if radii a,b<1 and angle
<=pi/3 then squared distance <=a^2+b^2-ab<1 (convexity on the unit
square, or maximizing in each variable). A coincident center precludes
any other such site. Thus there cannot be six neighbors. The collapsed
transport graph P has outdegree <=5 and indegree <=4; a matched
original vertex has outdegree <=4. Its arc count is O(n), and all arcs
have length <2.

Let W be any subset of A with diameter strictly below D. Put

    F(W) = {b outside W : some a in W has an arc a->b}.

Taking Z=(U\W) union F(W), all remaining reachable vertices belong
to W. Equation (3) implies

    |U\W| + |F(W)| >= Delta+1.                              (4)

Here the sets on the left are disjoint because no arc enters U.
This is a vacancy-transport frontier condition; it is not a statement
that approximate triangles alone supply a favorable W. It permits
a direct check of seams in original near-lattice charts.

More strongly write s=n-q. Since Q itself lies in int K, global
optimality implies s>=1. There are exactly |U|=s+Delta unmatched
originals. For ANY subset S of U of size s, delete U\S (cost Delta).
Equation (3) says the union of reachability sets from S contains
BOTH endpoints of some original diameter chord. Deletion of other
sources does not change these paths, since no arc enters any source.

In particular for q=n-1, EVERY unmatched original has an individual
reachable set of diameter D. At least one of its two reached diameter
endpoints is at distance >=D/2 from that source. Any directed path
to this endpoint has more than D/4 arcs, since each arc has length
strictly below two. This is a genuine necessary nonlocality condition
on all near-full candidate phases, for ANY chosen maximum matching.

For general s>=1 call an unmatched source short if its reachable
vertices all lie within distance D/4 of it. There are at most
16(s-1) short sources. Indeed place K in an axis-parallel square of
side D (coordinate ranges <=D) and partition it into 16 squares of
side D/4, with disjoint boundary assignment. If s short sources
belong to a single square, every pair of vertices in their combined
reachable sets is at distance <=D/2+sqrt(2)D/4<D, contradicting
the previous s-source condition. Thus each square contains <=s-1.
In particular a near-full phase with |U|>16(s-1) requires a long
transport path of length >D/8 arcs from at least one unmatched source.

## 4. Exact finite decision procedure and separating example

For a fixed phase construct any maximum matching, its collapsed graph
P and the original diameter graph G. Search vertex deletions of size
<=Delta, accepting a certificate iff their reachable induced graph
has no diameter edge. By (2) this decides EXACTLY whether that mixed
phase yields a strict-diameter competitor. No enumeration of diameter
covers or all independent sets is needed. For small Delta, at most
sum_{i=0}^Delta binom(n,i) reachability tests suffice. This is an
exact certificate procedure, not a claimed polynomial algorithm for
arbitrary Delta. An equivalent optimization is a node-split implication
system: force source-input reachability, require output->input along
each original arc, forbid both diameter endpoint outputs true, and
minimize the number of deleted internal input->output implications.
All undeleted constraints are 2-CNF; this formulation needs no new
external complexity assertion.

Abstract example (not asserted geometrically realizable): A={0,...,5},
Q={0,...,4}. B has q0 adjacent to a0,a1,a2, q1 to a2,a3,
q2 to a2,a4, q3 to a2,a5, q4 isolated. M matches a2..a5 to
q0..q3 respectively. Thus Delta=1, U={a0,a1}, all A reachable.
Let G be the matching (a0,a3),(a1,a4),(a2,a5), so tau(G)=3.
The unweighted cover test and empty-separator test both pass.
But Z={a2} leaves R_Z={a0,a1}, edgeless, so lambda<=1=Delta.
The mixed independent set {a0,a1,q1,q2,q3,q4} has size six.
This separates the new shared-bottleneck certificate from both
cover-size and empty-separator bounds.

## 5. Scope and next mathematical target

The previous periodic local-gain countermodel does not defeat this
nonlocal criterion: a separator may transport deletion slack through
many conflict cells while avoiding paying separately for each diameter
terminal. To exploit the >n/19 nonunit matching, one still must choose
an interior near-full candidate Q and establish a small transport
separator (or violate a source/frontier condition) for the actual
original coordinates. A local near-unit triangle or a new optimal
configuration alone does not prove the universal exact original
triangle assertion. No such extraction, unrestricted root proof,
native Lean result, or upstream publication is asserted here.
