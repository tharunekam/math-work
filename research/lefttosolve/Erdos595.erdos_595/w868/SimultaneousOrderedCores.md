# Simultaneous ordered face cores and countable minimum-separating orders

Written ZFC supporting theorem, 2026-12-08. This extends
OrderedLinkForestDefect.md from a single order to arbitrary countable
families of orders, and obtains a two-sided finite rank criterion.
It is not a construction of an Erdős 595 witness.

## 1. Simultaneous peeling for countably many orders

Let S be any family of distinct triangles of a simple graph G. A splitter
of S is a map from E(G) to N such that no triangle in S has three equal
edge colours. A subset admitting a splitter will be called small.
Small triangle families are closed under finite unions, by taking a
finite product of palettes. Countable unions are not justified by
that argument: a countable product of countable palettes need not
be countable.

Fix a nonempty countable family (order_i) of total vertex orders. For
each order define the upper edge u_i(T) to be the edge opposite the
least vertex. The i-link at x of a face family A has an edge yz just
when xyz is in A with least vertex x in order_i. Delete from A every
face T for which, for at least one i, either
  (a) the edge u_i(T) has only finitely many faces with that same
      upper edge in A; or
  (b) the edge opposite the least vertex is a bridge in its i-link.
At limit ordinals intersect. The resulting stationary family C is the
greatest subfamily of S satisfying both requirements (infinite upper
books, and every represented link edge lies on a finite cycle) for
every i. Indeed a family satisfying the requirements remains present
at all stages by monotonicity. Stabilization follows from set-sized
cardinality, since every nontrivial successor removes a different face.

To split the removed faces one must do more than separately
split each of countably many orders.
For each removed face pick one responsible index i and reason. Denote
the bridge-tagged and finite-book-tagged families for that i by B_i and
U_i. For a fixed i, B_i forms forests in the links: a finite cycle
among its tagged faces would contradict the bridge condition of a
face of earliest deletion rank. For a fixed i and edge e, only
finitely many U_i faces have upper edge e; at the first stage the
i-book is finite and nonempty all its members are deleted, so no
later U_i face can use that upper edge.

This proves that each B_i and U_i has a splitter by the single-order
lemma. It does NOT by itself prove that the union has one: the
countable product of countable edge palettes can be uncountable.
Consequently the unconditional simultaneous peeling theorem is
restricted here to FINITELY MANY orders. For finitely many orders
take the finite product of the individual splitters; this splits
every removed face. Therefore S is countably splittable iff its
stationary common core C is. The argument also works if there are countably many indices and the set of indices
of incident tagged faces at each edge is finite: colour each edge
by its finite set I(e) of such indices, and the tuple of its
individual splitter values at those indices. This is a countable
palette. A monochromatic tagged triangle has a common I(e) containing
its own tag i, so its splitter for i gives a contradiction.

No unrestricted countable-order simultaneous deletion assertion is
made. The finite case is exact and requires no local finiteness.

### Why arbitrary countable unions really can fail

This is not merely an objection to the particular proof by product
palettes. On arbitrary simple graphs the countable-union claim is
false, even when all the separate palettes have just two colours.
Let V have cardinality continuum-successor and use the complete graph
on V. Inject V into binary functions on a well-ordered index set of
cardinality continuum; this is possible since continuum-successor
is at most 2^continuum. Colour each edge by the first coordinate
where its two endpoints differ. This is a triangle-free edge colouring
with continuum colours: three binary sequences cannot be pairwise
different at the same coordinate. Code its coordinate colours by
distinct infinite binary sequences. For each n, take S_n to consist
of triangles on which the n-th bit of the edge code is not constant.
The n-th bit splits S_n with two colours. Every triangle belongs to
some S_n, by the first-difference property and injectivity of the codes.

Yet the union of the S_n, the full triangle family, has no countable
splitter, by the classical Erdos-Rado relation
(2^aleph_0)^+ -> (aleph_1)^2_{aleph_0}. This counterexample is NOT
K4-free, and it does not show failure of the specific simultaneous
peeling operator. It does rule out a general countable-union palette
lemma for arbitrary triangle constraint families. A solution based on
countably many ordered cores must use their extra structure or the
K4-free hypothesis, rather than only individual splitters.

## 2. Exact finite multi-order rank and a two-sided obstruction

For a finite nonempty index set I, and for each i and graph edge e,
fix a nonnegative integer capacity d_i(e). Let r_i(A) be the sum of
graphic incidence ranks in the least-vertex links for order_i of
a finite family A, and U_i(A) the set of its upper edges in that
order. Define

    D_I(A) = |A| - sum_i (r_i(A) + sum_{e in U_i(A)} d_i(e)).

Make separate spoke and upper-slot row spaces for each i. For a face
T the candidate vectors are its spoke incidence vector in each
i-space and all d_i(u_i(T)) upper-slot vectors of that i-space.
The sum of their spans on A has exactly the rank appearing in the
formula, by disjointness of the row spaces. Give EVERY candidate
choice an independent indeterminate indexed by the face and choice.
Use the sum of variable times candidate vector as the face column,
over the rational function field on those indeterminates over any
prime field (including Q).

The finite vector-space Hall argument of OrderedLinkForestDefect.md
applies verbatim to these finite sets of vectors. It gives rank

    |A| - max_{B subset A} D_I(B).

For clarity, adjoining that many independent dummy vectors makes
every dimension-Hall condition hold. Independent representatives
give the lower bound after dropping the dummy representatives.
A nonzero determinant of a representative selection is the
coefficient of its unique monomial in the corresponding generic
minor. Conversely every B gives the matching upper bound by its
candidate span. This proves the formula in every characteristic.

In particular if all finite subfamilies have nonpositive defect,
they can each be partitioned among the i-spoke forests and the
individual i-upper slots. Finite product compactness on the finite
choices per face gives a single such partition for S. (A finite
link cycle or a repeated slot is a finite forbidden assignment.)
Each spoke family has a binary splitter by separately bipartitioning
the least-vertex links. Each upper family has a countable splitter
by the capacity-label and conflict-graph argument of the single-order
lemma. The finite product of the resulting palettes splits S.

Hence any nonsplittable S has a finite deficient family. In an
inclusion-minimal such family A, every T lies on a cycle in its
own least-vertex link for EVERY i. To see this, first show each
represented upper edge e in each i has more than d_i(e) faces:
deleting its full book decreases the face count by m, the capacity
sum for that i by d_i(e), and cannot increase any other rank or
capacity term. If m <= d_i(e) the defect cannot decrease, contrary
to minimality. Then removal of an individual face does not change
any capacity sum (a disappearing book of size one has capacity zero).
If removal decreased even one of the r_i by one, the defect would
not decrease. Thus removal preserves every r_i, and the face is
a nonbridge in every corresponding link.

Apply with a total order and its reverse. Every face of the SAME
finite family lies on a cycle in both its least-vertex and its
greatest-vertex links, and every represented upper or lower edge
has more lower or upper tips respectively than its independently
prescribed finite capacity. This differs from two unrelated
applications of the single-order theorem, which need not yield
the same face family. In a K4-free graph all these link cycles
have length at least four.

For a graph with no countable triangle-free cover, any countable
edge colouring has a colour class that is itself nonsplittable.
The preceding theorem holds in that fixed colour graph for every
finite family of orders and capacities. Removing a set of at most
continuum vertices preserves its nonsplittability, since the
internal edges on that set have a countable bipartite cover, and
the crossing edges are bipartite. Thus each finite-order demand
has continuum-successor many pairwise vertex-disjoint finite
monochromatic witnesses, by recursion. The same argument works
for kappa many at a least-cardinality witness of size kappa.

The small-kernel criterion also extends to this multi-order
matrix: a column basis omits h faces if its kernel dimension is h.
The basis faces are splittable. Charge one edge per omitted face.
The complement of the charged edges is splittable; so the graph
is coverable iff the charged-edge graph is. In particular for
h <= continuum the whole graph is coverable. These assertions use
only a finite product of palettes.

## 3. A countable family that can test every marked vertex of a
finite set, at size at most 2^continuum

The following separate ZFC lemma identifies a possible route to
all-centre link obstructions and exactly why the preceding argument
does not yet give one.

If |V| <= 2^continuum, there is a countable family of total orders on V
such that for every finite nonempty F subset V and each x in F,
some order makes x the least of F.

Proof. Inject V into binary functions on an index set J of cardinal
continuum, equipped with a well-order. Inject J into the set of
binary sequences of length omega, writing s_j for its image.
For each n and each map f from binary strings of length n to {0,1},
define a lexicographic order on V. At a first differing coordinate
j use the sign f(s_j restricted to n): the indicated bit is smaller.
There are countably many such (n,f), since each n gives finitely
many f. For fixed F and x, collect the finitely many first-difference
coordinates j(x,y), for y in F minus {x}. Choose n so that their
distinct s_j have distinct length-n prefixes. Specify f on those
prefixes to equal the bit of x at j, and extend arbitrarily.
The resulting order places x before each other y in F. Each such
lexicographic order is a genuine total order: for any three
distinct sequences, compare at their earliest differing
coordinate, and if two agree there use their own later first
difference. This proves transitivity and the claim.

In particular every marked vertex of every triangle can be its
least vertex in some order from the SAME countable family. If
unrestricted countable-order simultaneous peeling preserved
nonsplittability, the stationary family would have cycles at all
three vertices of every face and infinite common-neighbour books
at every represented edge. The obstruction to that inference
is exactly the countable palette product issue in Section 1.
The finite multi-order theorem remains valid; one may prescribe
arbitrarily many orders in a single finite demand, but one may not
take the limit without a further uniform splitting lemma.

## 4. Scope and verification

These are written deductions from the previously recorded
single-order theorem and finite vector-space Hall proof. No Lean
kernel check, independent review, positive infinite construction,
or root result is claimed. In particular the common-core theorem
is stated only in the finite-index or finite-local-tag setting.
