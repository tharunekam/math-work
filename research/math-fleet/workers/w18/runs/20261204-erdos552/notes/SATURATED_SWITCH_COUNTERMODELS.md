# Saturated near-square graphs with many large independent defect neighborhoods

Worker w18, Erdős 552(ii), 2026-12-04. Proof on paper, with a separate exact
finite graph checker. This is not a Lean proof of the construction or of
the root problem. It applies to a sparse sequence of graph orders.

## Statement

For every power of two q≥8, there is an **edge-maximal** C4-free graph G on
N=q²−1 vertices with minimum degree q−1>√N−1. Let E join distinct vertices
with no common neighbor in G. At least q(q−4) vertices have an independent
set of q−2 vertices in their E-neighborhood. These centers have density
tending to one. If the induced graph E−U has independent neighborhoods
of size at most B (that is, every neighborhood has independence number at
most B), then

    |U| ≥ q(q−4)(q−2−B)/(2q−2).

For any fixed B this is (1/2−o(1))N. In particular no deletion of o(N)
defect vertices makes E a line graph or permits an edge-covering clique
family with at most B cliques through each vertex. This concerns induced
subgraphs of E; deleting vertices of G and then *recomputing* its defect
is a different operation.

## The base graph and its three-step paths

Use the nonzero vectors in F_q² with alternate bilinear form
B((x,y),(s,t))=xt+ys. In G₀ two vectors are adjacent when B(u,v)=1.
The q neighbors of u form the affine line L_u. Distinct base points
give distinct lines (including nontrivial scalar multiples, whose
lines are parallel and distinct). The lines L_u,L_y intersect once if
u,y are linearly independent and are disjoint if they are proportional.
Consequently G₀ is simple, q-regular and C4-free.

For every distinct nonadjacent u,y in G₀, there are at least q−1 edge-disjoint
three-step paths u,z,b,y. Indeed choose z∈L_u. If z,y are independent
there is a unique b∈L_z∩L_y. At most one z on L_u is proportional to y,
because the line of multiples of y passes through zero whereas L_u does
not. The map z↦b is injective: otherwise L_b and L_u would contain two
different z's, forcing b=u, impossible since u is not adjacent to y.
The nonadjacency also ensures the paths are simple. Their middle edges
cannot repeat with reversed orientation either: that would require two
distinct points in L_u∩L_y. Thus losing one edge can destroy at most one
path in this chosen collection.

## Disjoint switches

Put k=(q−4)/2. Choose 2k distinct nonzero field elements in pairs (A_j,B_j).
For each pair A,B, take a=(0,1/A), w=(0,1/B). Their neighbor sets are the
two vertical lines with abscissae A,B. Between those two lines the original
edges form precisely the perfect matching

    z=(A,t)  ↔  p=(B,(1+Bt)/A),  for t∈F_q.

Delete this whole matching and add the single edge aw. Do this for all k
pairs. The kq deleted edges form one matching on off-axis vertices. The k
inserted edges form one matching on Y={(0,y):y≠0}; there were no G₀-edges
inside Y. The resulting G therefore has minimum degree q−1.

It has no C4. A cycle containing exactly one new aw would need an old
three-step path from a to w, but all the requisite matching edges between
L_a and L_w were removed. Two new edges in a four-cycle would have to
occupy opposite positions, since they form a matching. All four vertices
would then lie on Y, where the only edges are that matching.

## Every missing edge is blocked

For a deleted matching edge zp, the three old/new/old edges z−a−w−p form
a surviving path: z,a and w,p are axis-to-off-axis edges and were never
deleted. Re-inserting zp would close a C4.

Consider instead a nonedge u,y of G₀ that was not one of the inserted
pairs a,w. Take the ≥q−1 edge-disjoint three-step paths described above.
Deleting the entire matching can destroy at most **two** paths at their
end edges, because at most one deleted edge meets each endpoint.

Fix one paired set of columns A,B and orient a path from u toward y.
At most one of its middle edges can be deleted with z on column A and b
on B, unless L_u is column A and L_y is column B. Indeed if either line
differs from the corresponding column their intersection has size at most
one, and the deleted edges between columns are a matching. The exceptional
pair of lines gives exactly u=a, y=w and is already excluded. The opposite
orientation costs at most one more path, by the same reasoning. Over all
paired columns at most 2k paths are destroyed at middle edges. There is a
surviving path because

    q−1 > 2k+2 = q−2.

Re-inserting *any* nonedge of G creates a C4. This is edge-maximality on
the fixed vertex set, not maximality inside a restricted construction class.

## Independent neighborhoods at many centers

Every deleted edge up has two off-axis endpoints. For its orientation
u→p take the off-axis leaves in L_p other than u. There are exactly q−2:
L_p meets Y in exactly one point, and u is off-axis. Each leaf z had p as
its unique common neighbor with u. Deleting up removes it. Any reintroduced
common neighbor for u,z would require a new edge incident to one of them,
impossible because both are off-axis. Thus every leaf is an E-neighbor of
u. Two distinct leaves still share p in G: the only deleted edge incident
to p is up. They are independent in E. All 2kq=q(q−4) oriented centers
are distinct, since the deletions form a matching.

Now count the specified center-leaf incidences. Removing a center erases
q−2 incidences in that role. A vertex is a leaf of at most q centers: their
distinct partners p must be original G₀-neighbors of that vertex. Removing
h vertices therefore erases at most (2q−2)h incidences. If at most B leaves
remain at each surviving center, at most 2kqB incidences remain. This gives
the claimed bound. In a line graph a vertex neighborhood is the union of at
most two cliques (use the endpoints of its representing edge); bounded
clique membership similarly gives bounded neighborhood independence.

## Verification, and what is still possible

`check_saturated_switches.py` independently computes neighborhoods of the
modified graph. It checks the codegree of each vertex pair, verifies that
every nonedge has a length-three path, and checks all specified central
vertices and leaf sets. `saturated-switch-checks.json` records every
source hash and the results:

| q | N | switches | minimum degree | nonedges checked | centers | independent leaves |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 63 | 2 | 7 | 1,715 | 32 | 6 |
| 16 | 255 | 6 | 15 | 30,435 | 192 | 14 |
| 32 | 1,023 | 14 | 31 | 506,819 | 896 | 30 |

Saturation suffices in the all-orders Ramsey witness condition, but does
not force the proposed clique geometry, even outside o(N) vertices. The
construction still admits bounded edge repairs back to G₀. A minimum-degree
witness can also be chosen to *maximize* the number of edges subject to its
minimum-degree requirement; edge-maximality alone need not maximize that
number. Neither an extremal-edge structural theorem nor a structure theorem
up to bounded edge repairs is excluded. These orders q²−1 do not cover
every sufficiently large N and do not disprove the root.
