# Local clique geometry is not forced by the full near-square hypotheses

Date: 2026-12-04 UTC. Worker w18, Erdős 552(ii).

Status: direct paper proofs and exact finite enumeration. No new Lean theorem
is claimed. The previously verified Lean modules remain unchanged. The root
conjecture remains open.

## 1. The structural question and the answer established here

Let G be C4-free, of order N, with minimum degree at least sqrt(N)-C for
fixed C. Let E join distinct vertices with no common neighbor in G.
The exact adjacency and commutator identities hold for all the graphs below.

Even when C=1, these hypotheses do NOT imply any of the following proposed
local inputs for clique geometry:

1. A bounded upper bound, depending only on C, for the number of common
   E-neighbors of an E-nonadjacent pair.
2. A positive lower bound, tending to infinity with sqrt(N), for common
   E-neighbors across an E-edge, even when both endpoints and the whole
   defect graph have degrees proportional to sqrt(N).
3. A bounded number of cliques through each vertex covering all incident
   E-edges; in particular they do not imply that E is a line graph.
4. Restoration of property 3 by deleting only o(N) exceptional vertices.

The countermodels are obtained by deleting a matching from an explicit
regular graph. They therefore preserve the exact full hypotheses, rather
than merely realizing a formal matrix or moment model. They do not rule
out a theorem allowing a bounded number of edge repairs per G-vertex,
and they do not rule out the existence of some large cliques in E. In fact,
the original defect cliques remain present in these constructions.

## 2. Base graph

Let q be a power of two and let

    V=F_q^2 minus {(0,0)},
    B((x,y),(u,v))=xv+yu,
    p adjacent_G0 r iff B(p,r)=1.

As proved in REGULAR_LINEAR_DEFECT_MODELS.md, G0 has order N=q^2-1,
is q-regular and C4-free, and has exactly one common neighbor for any
linearly independent pair. Distinct proportional vectors have no common
neighbor. Its defect E0 is the union of q+1 cliques, one on each
one-dimensional subspace's q-1 nonzero vectors.

Deleting any matching produces a C4-free G with

    minimum degree >=q-1 >sqrt(q^2-1)-1.

Also E contains E0, so its minimum degree is at least q-2. Thus all defect
vertices, not just a selected exceptional pair, have large degree.

## 3. One explicit matching destroys both codegree conditions

Assume q>=4, and choose c in F_q minus {0,1}. Define

    v=(1,0),        w=(0,c),       a=(0,1),
    h=(c^(-1),1),
    z_t=(1,t),      b_t=(c^(-1),1+t/c)  for t in F_q^*.

Delete the following q edges from G0:

    {v,a}, and {z_t,b_t} for all nonzero t.               (1)

### 3.1 Complete endpoint and degree audit

The first edge exists because B(v,a)=1. Each remaining edge exists because

    B(z_t,b_t)=1+t/c+t/c=1.

The sets Z={z_t:t!=0} and T={b_t:t!=0} lie on distinct vertical lines,
x=1 and x=c^(-1), because c!=1. Both parametrizations are injective.
Neither set contains v or a: v is the omitted t=0 point on the first line,
and a has first coordinate zero. Neither set contains w, whose first
coordinate is also zero. Thus all 2q endpoints in (1) are distinct.
The deletion set is a matching, and every degree drops by at most one.

The point h is not a deletion endpoint. It is on the second vertical line,
but would require t=0 in the b_t parametrization; it is not on the first
line because c!=1. Also h differs from v,w,a. The edges vh and wh remain.

There are no collinear exceptions in the common-neighbor statements below:
B(v,z_t)=t!=0 and B(w,z_t)=c!=0, so both pairs are linearly independent.
Their unique original common neighbors are respectively a and b_t, as is
checked directly from the displayed form. The deleted edge va removes the
first common neighbor; the deleted edge z_t b_t removes the second.

Therefore every z_t is a common neighbor of v and w in E, while v and w
themselves are E-nonadjacent because their unique G-common neighbor h was
retained. In particular,

    |N_E(v) intersection N_E(w)| >=q-1.                  (2)

This already refutes every upper bound depending only on C, with C=1.

### 3.2 Exact defect neighborhoods at the distinguished pair

The matching deletion rule gives the following exact sets. Write

    U={(r,0):r!=0,1},
    W={(0,r):r!=0,c}.

Then

    N_E(v)=U union Z union {b_1},
    N_E(w)=W union Z.                                   (3)

These unions are disjoint. Consequently

    degree_E(v)=2q-2,
    degree_E(w)=2q-3,
    N_E(v) intersection N_E(w)=Z.                       (4)

To verify (3), an off-diagonal codegree can disappear under a matching
deletion only when exactly one edge of its unique length-two path is
deleted. The loss of va gives Z as new E-neighbors of v. Among v's other
old G-neighbors, only z_1 is a matching endpoint; its partner b_1 supplies
the last additional E-neighbor. For w, the q-1 matching endpoints b_t in
its G-neighborhood have precisely the partners z_t, and w is unmatched.

### 3.3 A high-degree E-edge with no common E-neighbor

Suppose additionally c^2+c+1!=0; such c exists whenever q>=8. Put z=z_c.
The pair vz is an E-edge. Its defect neighborhoods have degrees

    degree_E(v)=2q-2,       degree_E(z)=2q-1.

An explicit description of the second one is

    N_E(z)=
      ({lambda*(1,c):lambda!=0,1})
      union ({(r,c):r in F_q, r!=1})
      union {v,(c^(-1),c^(-1))}.                       (5)

Indeed z is matched to b_c=(c^(-1),0), whose other neighbors form the
horizontal set in (5). Among the other matched neighbors of z, a has
partner v, and z_(c+1) has partner b_(c+1)=(c^(-1),c^(-1)).

Intersect (5) with N_E(v) from (3). Neither U nor Z contributes a point.
The only possible remaining point is b_1, which belongs to the horizontal
set exactly when 1+c^(-1)=c, equivalently c^2+c+1=0. Under the stated choice
of c the intersection is empty. Hence

    v adjacent_E z,       |N_E(v) intersection N_E(z)|=0. (6)

The entire graph E has minimum degree at least q-2. Thus the failure in
(6) cannot be dismissed as an edge involving a low-degree defect vertex.

## 4. Many large induced stars and robustness against vertex removal

Let M be any matching in G0 and let G=G0-M. For each oriented matching edge
u p(u), define

    L_u=N_G0(p(u)) minus {u}.

Every point of L_u becomes an E-neighbor of u: its unique old common
neighbor with u was p(u), and the edge u p(u) was deleted. But distinct
points of L_u still share p(u) as a G-neighbor, because no other edge
incident to p(u) was deleted. Thus L_u is an independent set in E of size
q-1, and the induced graph on {u} union L_u is K_(1,q-1).

A greedy maximal matching has at least

    |M| >= Nq/(4q-2)

edges. Each selected edge accounts for at most 2q-1 original edges, and
G0 has Nq/2 edges. Hence at least Nq/(2q-1) vertices, asymptotically more
than half the graph, are centers of these induced stars.

This also prevents repair by removing o(N) vertices. Fix a constant B and
suppose deleting a vertex set U of size h leaves no independent set of
size B+1 in any remaining defect neighborhood. There are initially
2|M|(q-1) center-leaf incidences. Deleting a center removes at most q-1
of them. Every vertex is a leaf for at most q centers: its corresponding
partners p(u) must belong to its q-element G0-neighborhood, and p is
injective on matched vertices. Deleting h vertices therefore leaves at
least

    2|M|(q-1)-(2q-1)h

incidences. The assumed neighborhood bound makes that number at most
2|M|B. It follows that

    h >= 2|M|(q-1-B)/(2q-1)
      >= Nq(q-1-B)/(2q-1)^2.                            (7)

For fixed B, the last ratio tends to N/4. In particular an o(N)-vertex
exceptional set cannot make these defect graphs line graphs (B=2), nor
give an edge-covering clique geometry with bounded clique membership.

An edge repair is a different question: adding back M restores G0. The
counterexample does not preclude structural results stated up to such
repairs, and it must not be cited as doing so.

## 5. Comparison with the unmodified known families

The standard examples do have explicit clique geometries, but different
ones. This does not make those geometries consequences of the hypotheses.

### Odd-characteristic conic deletion

As shown in ODD_SLACK_SHARPNESS.md, E is L(K_(q+1)) on the external points,
plus isolated internal points. An E-edge has q-1 common E-neighbors, and
two nonadjacent nonisolated vertices have four. Each nonisolated vertex
belongs to two tangent cliques. Pairs involving isolates have codegree zero.

### Characteristic-two regular symplectic graph

Here E=(q+1)K_(q-1). Each E-edge has q-3 common E-neighbors, nonadjacent
pairs have none, and every vertex belongs to one clique. Matching deletion
destroys the edge-covering geometry as proved above while reducing G's
minimum degree by only one.

### Characteristic-two conference cover

Use the construction in COVER_LANDSCAPE.md: Q is a power of two,
q=Q-1, and vertices (i,x) range over (F_Q^*)^2. The graph matching between
distinct fibers is x mapped to (i+j)/x. Its two omitted cross-fiber
two-step multipliers are 1 and j/i. Therefore its defect graph is exactly

    (i,x) adjacent_E (j,y) iff the distinct vertices satisfy
    i=j, or x=y, or x/i=y/j.                            (8)

This is the Latin-square graph of the multiplicative group. It is regular
of degree 3(q-1); adjacent defect codegree is q, and nonadjacent defect
codegree is six. These counts follow by intersecting the three coordinate
classes; the finite checker independently verifies them below.

Each vertex belongs to three q-point cliques. The defect is already not a
line graph: at (1,1), choose a!=1 and c outside {1,a}. The vertices
(1,a), (a,1), and (c,c) are three mutually E-nonadjacent neighbors, because
the multiplicative group has odd order and a^2!=1. Thus there is an induced
claw even in this unmodified infinite family.

## 6. Exact identities do not supply the missing local estimates

Every graph constructed above satisfies the verified identities

    A^2+E=diag(degree_G-1)+J,
    (AE-EA)_vw=(degree_G(v)-degree_G(w))(1-A_vw).

Therefore these identities together with the full minimum-degree and
C4-free assumptions cannot imply any of the false local bounds in Section1.
The commutator controls the difference of two mixed intersection counts;
it does not separately bound either count or either defect codegree.

One exact local structure is always present: N_G(v) is an independent
set in E, and each E-nonadjacent pair lies in precisely one such set.
Equivalently, the complement of E has an edge decomposition into the
cliques N_G(v), with their sizes and vertex memberships prescribed by G.
This is a symmetric partial incidence structure. It does not provide the
needed clique geometry on E itself, as the explicit countermodels show.

A full-hypothesis structural theorem would need an additional invariant
or a repair procedure that goes beyond these uniform local codegree
conditions. No such theorem is claimed here.

## 7. Finite validation

check_defect_structure.py constructs the binary fields directly and checks
every distinct pair for G-codegree at most one. The recorded run passed:

- Four explicit matching countermodels at q=4,8,16,32. The E-nonadjacent
  pair has exactly q-1 common E-neighbors. At q=8,16,32 the specified
  high-degree E-edge has zero common E-neighbors.
- Four greedy-matching examples at the same q. Every matched endpoint
  has all q-1 asserted independent defect neighbors. The numbers of
  such centers are 14/15, 62/63, 250/255, and 1018/1023, respectively.
- Three conference examples at Q=4,8,16, with all the exact degree and
  adjacent/nonadjacent codegree formulas in (8) verified.

See defect-structure-checks.json for the complete exact output. This is
finite enumeration evidence accompanying the paper proof, not a Lean
verification receipt for the infinite constructions.

## Maximality matters for the original question

Every finite C4-free graph can be extended on the same vertex set to an edge-maximal C4-free graph by repeatedly adding allowable edges. Minimum degree cannot decrease. Thus the all-orders Ramsey witness may be required to be edge-maximal without loss of generality. The examples obtained by deleting a nonempty matching are not edge-maximal: every deleted edge can be restored individually. No conclusion about all edge-maximal extensions is asserted by these matching-deletion arguments.
