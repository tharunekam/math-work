# Global interpolation through incidence designs: exact constraints and barriers

Date: 2026-12-04. Lane: w18, full Erdős552(ii). This is mathematical research
support, not a solution of the conjecture. The arguments below concern
specified construction mechanisms; none rules out all dense C4-free graphs.

## 1. The symmetry requirement is substantial

A linear incidence system with N points and N blocks gives an N-by-N zero-one
matrix A after a bijection between points and block labels has been selected.
Pairwise block intersections at most one mean that the bipartite incidence
graph is C4-free. To obtain the graph needed by552(ii) on N vertices, the
off-diagonal matrix must also be symmetric. Merely retaining the bipartite
incidence graph gives 2N vertices and degree around √N; its ratio of minimum
degree to the square root of its order is about 1/√2, which is insufficient.

A concrete warning is the Fano incidence system indexed by Z/7Z, with
blocks i+{0,1,3}. Every row and column has three incidences, and every pair
of rows intersects exactly once. Under the literal label identification,
symmetrizing by taking A OR Aᵀ and deleting loops produces the circulant
graph with steps ±1 and ±3. It has the four-cycle

0, 1, 4, 3, 0.

Taking A AND Aᵀ instead leaves no edges: the only common offset in
{0,1,3} and its negative is zero, which is removed as a loop. This example
is a valid projective-plane incidence design, yet both naive operations
fail under the arbitrary identification.

The familiar successful identification uses inversion: replacing the block
label i by −i produces adjacency x+y∈D for the difference set D. This is
the Sidon sum-graph mechanism. It supplies symmetry from the translation
structure, rather than from the linear-incidence property alone.

## 2. Any successful union symmetrization must already be almost reciprocal

Let A be any N-by-N zero-one matrix, with N≥1. Define

- I = number of off-diagonal incidences A_ij=1;
- U = number of unilateral incidences A_ij=1, A_ji=0, with i≠j;
- H = the undirected graph obtained from A OR Aᵀ with its diagonal removed.

Counting ordered adjacent pairs gives the exact identity

\[
2e(H)=I+U.
\]

For a C4-free graph on N vertices, the two-path inequality and
Cauchy–Schwarz give

\[
\frac{2e(H)}N\le\frac{1+\sqrt{4N-3}}2\le\sqrt N+\frac12.
\]

Therefore any C4-free output must satisfy

\[
\boxed{U\le N\frac{1+\sqrt{4N-3}}2-I.}
\]

If each row of A has at least d incidences, then I≥N(d−1), allowing one
diagonal incidence per row. In particular, d≥√N−C implies

\[
\boxed{U\le(C+3/2)N.}
\]

With no diagonal incidences, the sharper upper bound is (C+1/2)N.
Thus among the Θ(N^(3/2)) incidences needed at the target density, only
O(N) can be unilateral. A generic linear design cannot be turned into the
required graph just by taking the union with its transpose: almost all
incidences must already be paired reciprocally under the chosen duality.

For a projective plane of order q, N=q²+q+1 and every row has q+1 ones.
Writing T for the number of diagonal incidences, I=N(q+1)−T. Here the exact
average-degree bound equals q+1, so the conclusion sharpens to U≤T.
This is a restriction on the selected labeling, not a proof that suitable
polarities or approximate dualities never exist.

## 3. Direct products and degree-preserving covers do not interpolate the density

The categorical graph product has adjacency

(g,h) ~ (g′,h′) iff g~g′ and h~h′.

If G has a vertex g with two distinct neighbors g₁,g₂, and H has a vertex h
with two distinct neighbors h₁,h₂, the product already contains the cycle

(g,h₁), (g₁,h), (g,h₂), (g₂,h), (g,h₁).

All four vertices are distinct by the stated neighbor conditions and
looplessness. Thus taking products of nontrivial polarity graphs or their
incidence-derived graphs introduces a C4 immediately; multiplying algebraic
orders in this way cannot fill composite orders.

Replacing each edge by a matching between fibers, as in a graph cover, can
preserve C4-freeness, but it preserves the original degree while multiplying
the number of vertices. A k-fold cover reduces the degree/square-root-order
ratio by 1/√k. Restoring the degree would require substantially denser
relations between fibers, with new codegree-one constraints; the ordinary
cover does not supply them.

## 4. Edge repair after a small deletion is also blocked

Let P be the orthogonal polarity graph of a projective plane of odd
prime-power order q. The following is stronger than simply saying that the
surviving old induced graph was left unchanged: after deleting at most q−3
vertices, **no edge between old survivors can be added at all** while
retaining every surviving old edge and preserving C4-freeness.

### Counting three-edge paths

Let B be the symmetric incidence matrix of the polarity **with its absolute
loops retained**. Projective-plane incidence gives

\[
B^2=qI+J,\qquad B\mathbf 1=(q+1)\mathbf 1,
\qquad B^3=qB+(q+1)J.
\]

For two distinct nonadjacent points u,v, B_uv=0, so there are exactly q+1
length-three walks from u to v before the loops are removed. Let w be their
unique common point. Walks using a loop are precisely

- u,u,w,v if u is absolute;
- u,w,v,v if v is absolute;
- u,w,w,v if w is absolute.

These possibilities are distinct. In odd characteristic, no two distinct
absolute points are adjacent: a conic tangent meets the conic only at its
point of tangency. Thus if w is absolute, neither u nor v is absolute.
At most two of the listed walks contain loops. Every remaining walk is a
simple three-edge path, since a repetition of an endpoint would require
the absent edge uv. Therefore P contains at least q−1 such paths.

### Disjointness and consequences

The edges between N_P(u) and N_P(v) form a matching when the two neighborhoods
are regarded as two separate sets. Indeed, a vertex a∈N_P(u) differs from v,
and two neighbors of a inside N_P(v) would give a and v two common neighbors.
The corresponding statement holds on the other side. In the actual vertex
set, the two neighborhoods overlap in exactly the one point w.

Consequently the q−1 paths are edge-disjoint. Their internal vertices are
also disjoint except that w may occur in two paths, once in each role.
Deleting a set S of t old vertices, with u,v surviving, destroys at most
t+1 of these paths. At least

\[
q-t-2
\]

three-edge paths remain. If t≤q−3, adding uv creates a four-cycle. This
holds for every remaining old nonedge, so P−S is C4-saturated on its
surviving vertex set.

The edge-disjointness also yields an explicit rewiring cost. To introduce
even one original nonedge while keeping the same vertex set, one must first
remove at least q−1 original edges. After deleting t vertices, at least
q−t−2 additional original edges must be removed if this quantity is
positive. New vertices or other newly added edges cannot remove the
remaining old paths. These are lower bounds for creating one new old-old
edge; the costs cannot simply be summed over many proposed edges, since
one deletion may help several proposed additions.

This argument still allows extensive global rewiring. It rules out bounded
size edge switches as a mechanism for interpolating between the polarity
anchors while preserving most of the structure locally.

## 5. Uniform random greedy construction has a proved density limitation

The ordinary C4-free process—repeatedly choosing a uniformly random edge
whose addition preserves C4-freeness—does not normally reach the target
scale. Picollelli proved that its terminal maximum degree is
O((N log N)^(1/3)) with probability tending to one, and hence it has only
O(N^(4/3)(log N)^(1/3)) edges. This excludes that particular unmodified
random process as a high-probability route to minimum degree √N−O(1).
It does not exclude specially biased, algebraically seeded, or extensively
repaired procedures.

Primary source: Michael E. Picollelli, [The final size of the C4-free process](https://arxiv.org/abs/1010.5208),
also published in *Combinatorics, Probability and Computing* 20 (2011).

## Remaining constructive obligation

A viable unrestricted construction must produce, at every sufficiently large
order N, a symmetric N-by-N zero-one matrix with zero diagonal, row sums
at least floor(√N)−c, and inner product at most one between any two distinct
rows. A conventional linear
design has only the codegree half of this obligation. The symmetry must
either be built into the construction or obtained by a repair that preserves
the required degree at all vertices. No such all-orders construction is
established here.
