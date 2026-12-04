# Saturated near-square graphs violating local defect-codegree bounds

Date: 2026-12-04 UTC. Worker w18, Erdős 552(ii). These are paper proofs
with supplementary exact finite checks, not new Lean theorems. The verified
Lean sources are unchanged, and the root conjecture remains open.

Sections 2 and 3 give **different** edge-maximal graphs. The first disproves
a large adjacent-defect-codegree lower bound. The second disproves a
bounded nonadjacent-defect-codegree upper bound. Both have order q²−1 and
minimum degree at least q−1, where q is any power of two with q≥8.

## 1. Saturation is a legitimate additional assumption

At a fixed finite order, any C4-free graph can be enlarged to an
edge-maximal C4-free graph by successively adding admissible edges. Its
minimum degree cannot decrease. Thus the Ramsey witness problem may,
without loss, restrict attention to such maximal graphs. The earlier
matching-deletion graphs in DEFECT_GEOMETRY_COUNTERMODELS.md were not
maximal: adding back all deleted matching edges restored the original
symplectic graph. The constructions below explicitly address that gap.

Use the graph G0 on the nonzero vectors in F_q² from
REGULAR_LINEAR_DEFECT_MODELS.md. Vertices u,p are adjacent when

    B(u,p)=u₁p₂+u₂p₁=1.

Write L_u={p:B(u,p)=1}=N_G0(u). These are affine lines. Distinct vertices
have distinct polar lines: proportional distinct vertices give parallel
distinct lines, and linearly independent vertices give intersecting lines.

Every original nonedge u,y has at least q−1 internally directed paths of
length three u−p−b−y. Indeed, for p in L_u not proportional to y, the two
linear equations B(p,b)=B(y,b)=1 have a unique solution. At most one p
in L_u is proportional to y. All the resulting paths are simple since
u,y are not adjacent and the graph is loopless. The p vertices are all
distinct, as are the b vertices: two different p for the same b would
give two common neighbors of u,b. Here b cannot equal u since u,y are
nonadjacent. The underlying middle edges are distinct, even without
orientation: a reversed repetition would put two distinct points in
L_u intersection L_y, which has size at most one. Thus the q−1 paths are
edge-disjoint. For proportional u,y there are exactly q such paths.

A nonedge in a loopless graph is unaddable without making a C4 exactly
when its endpoints already have a three-edge path. This is the criterion
used to prove maximality below.

## 2. A single alternate completion preserves an induced star and a triangle-free defect edge

Start with the exact matching model from Section 3 of
DEFECT_GEOMETRY_COUNTERMODELS.md. Choose c differing from 0 and 1 and
satisfying c²+c+1≠0; there is such a c whenever q≥8. The vertices are

    v=(1,0),        w=(0,c),       a=(0,1),       h=(1/c,1),
    z_t=(1,t),      b_t=(1/c,1+t/c),   t≠0.

Delete va and all q−1 edges z_t b_t, a matching M of size q. Now add the
single **new** edge aw. Call the resulting graph H. It is not the completion
obtained by restoring the old matching. Its minimum degree is at least q−1.

### 2.1 C4-freeness and edge maximality

The original three-edge paths from a to w were exactly

    a−z_t−b_t−w    (t≠0),        and a−v−h−w.

This follows by listing all q vertices on L_a and their unique matching
neighbors on L_w. Every path was broken by M, so adding aw does not create
a C4. Conversely aw permanently blocks restoration of every removed edge:
the paths z_t−a−w−b_t and v−h−w−a survive in H.

Consider any other original nonedge {u,y}≠{a,w}. Of its original q−1 or
more edge-disjoint three-paths, at most two lose an endpoint edge, since
M is a matching. For a middle-edge deletion z_t b_t in the indicated
orientation, one must have z_t in L_u intersection L_a and b_t in L_y
intersection L_w. Unless (u,y)=(a,w), at least one is an intersection of
distinct affine lines, of size at most one. Both parametrizations are
injective, so at most one such t exists for that orientation. The same
applies to the reverse orientation. The extra deleted edge va kills at
most one further middle path. Thus at most five paths are broken. Since
q−1>5, a three-path survives. All remaining nonedges are therefore blocked,
so H is edge-maximal C4-free.

### 2.2 Defect properties that survive, and one that does not

Adding aw changes defect pairs only when one endpoint of the pair is a or
w. In particular the induced star on {v} union {z_t:t≠0}, with q−1 leaves,
is unaffected. The E-edge v z_c is also retained; before adding aw it had
no common defect neighbor by the calculation in the preceding note, and
adding a graph edge can only delete defect edges. Its final endpoints both
have defect degree 2q−2: v loses no defect incidence, while z_c loses the
one with w. The initial collinear-vector defect cliques remain intact:
the new edge connects two vectors in the same vertical ray, and does not
create any common neighbor for distinct points within a single ray.
Consequently the minimum defect degree is at least q−2.

Hence, at arbitrarily large q, a saturated G of minimum degree at least
sqrt(N)−1 has a high-degree defect edge of codegree zero, even though the
entire defect graph has large minimum degree. A uniform lower bound on
adjacent defect codegrees tending to infinity is false in the maximal case.

For clarity, the former large common-defect-neighbor set for the pair
v,w is **not** retained by this switch. The edge aw makes a a common
graph-neighbor of w and every z_t. The next construction supplies the
separate saturated counterexample to bounded nonadjacent codegrees.

## 3. Möbius-orbit column pairing forces large nonadjacent defect codegree

The general column-switch proof is given independently in the parent
multi-switch note. Here is a self-contained specialization and the
additional choice of columns that forces the large overlap.

On F_q minus {0,1} set

    T(A)=1/(A+1).

It permutes this set and T³(A)=A, since T²(A)=(A+1)/A. There are at most
two fixed points, the roots of A²+A+1=0. From each nontrivial orbit of
length three select one oriented pair (A,B=T(A)). All selected abscissae
are distinct and none equals 0 or 1. The number k of selected pairs obeys

    (q−4)/3 ≤ k ≤ (q−2)/3 ≤ (q−4)/2,     q≥8.

For every selected pair set a=(0,1/A), w=(0,1/B). Remove the complete
q-edge matching between the vertical columns L_a={x=A} and L_w={x=B}:

    (A,t) — (B,(1+Bt)/A),      all t in F_q.

Add the single edge aw on the vertical axis. The union of all removed
edges is one matching, and the added axis edges also form a matching.
Thus the minimum degree of the resulting graph H_T is at least q−1.

All old a-to-w three-paths run through the removed column matching.
Therefore no C4 contains just the new edge aw. A C4 containing two new
edges must have them opposite, since they form a matching, but then all
four cycle vertices would be on the vertical axis, where the original
graph has no edges. Thus H_T is C4-free.

Each deleted edge u−p is blocked by the path u−a−w−p. For any other
original nonedge, each switched pair removes at most two middle edges
from its original three-paths, by the affine-line intersection argument
of Section 2.1, unless that original nonedge is the new axis edge itself.
The full deletion is a matching, so at most two additional original
paths lose endpoint edges. Since q−1>2k+2, some three-path survives at
every remaining original nonedge. This proves H_T is edge-maximal.

### 3.1 Two explicit defect witnesses per Möbius orbit

Take the distinguished pair

    v=(1,0),      y=(1,1).

Both remain adjacent to h=(0,1), so v,y are E-nonadjacent. For every
selected A,B, the identity B=1/(A+1) gives these two deleted edges:

    p=(A,A+1) — z=(B,0),        p'=(A,1) — z'=(B,B).

Indeed 1+B(A+1)=0 and (1+B)/A=B. The first point p neighbors y in G0;
it was the *unique* common neighbor of y,z, since those two vectors are
linearly independent. Removing pz therefore gives the defect edge yz.
Also v,z are distinct proportional vectors, originally of codegree zero.
The new axis-axis edges affect neither pair, because v,y,z are off-axis.
Thus z lies in N_E(v) intersection N_E(y).

Similarly p' neighbors v in G0 and was the unique common neighbor of
v,z'. The removed edge p'z' gives the defect edge vz', while y,z' are
distinct proportional vectors. Again all endpoints are off-axis, so z'
is another common defect neighbor. The two witnesses on each B column
are different, and different selected pairs have different B. Hence

    v not adjacent_E y,
    |N_E(v) intersection N_E(y)| ≥ 2k ≥ 2(q−4)/3.          (1)

This disproves any C-only upper bound for nonadjacent defect codegrees
in saturated graphs, already at C=1. We prove a lower bound in (1),
not exact equality for every q.

The same H_T has 2kq matched off-axis centers, each with q−2 independent
defect neighbors: for a deleted edge u−p take all off-axis old neighbors
of p other than u. Their unique old common neighbor with u was p, and
they continue to share p pairwise. Adding axis-axis edges does not affect
any of these off-axis codegree tests. Thus the codegree obstruction and
positive-density unbounded induced stars coexist in one maximal family.

## 4. Exact finite checks and limitations

check_saturated_defect_switches.py imports the frozen field/graph routines
from check_defect_structure.py (SHA256 recorded in the output). At q=8,16,32
it constructs both graphs, checks every distinct vertex pair for codegree
at most one, and tests **every nonedge** for a three-step path. In the
three single-switch cases, 1,708; 30,360; and 506,416 nonedges were tested.
The specified defect edge had zero codegree and endpoint degrees 14, 30,
and 62 respectively (at each endpoint). In the three Möbius cases, 1,715;
30,405; and 506,695 nonedges were tested. The observed common-defect counts
were 4, 8, and 20, equal to the proved counts of distinct named witnesses
in these finite instances.

All assertions passed. See saturated-defect-switch-checks.json. These finite
checks support the paper derivations; they are not Lean checker receipts.

These results exclude the stated *uniform local* clique-geometry conditions
even after passing to edge-maximal graphs. They do not show that saturated
graphs lack all large defect cliques, or that no weaker global structural
or edge-repair theorem can hold. They establish feasible sparse parameter
families and do not resolve the quantifiers of Erdős 552(ii).
