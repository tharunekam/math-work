# Ordered link-forest defect, arbitrary upper-edge capacities, and simultaneous face cores

Written ZFC supporting result, 2026-12-08. It refines the ordered
necessary conditions of GenericSectionOptimization.md. Unlike the
selected flat-section matrix, this is a combinatorial perturbation
matrix with independent variables for each face and slot. No claim that
it is a twisted boundary, a Lean receipt, or an original solution.

## 1. An exact finite rank formula

Let G be a simple graph with any total vertex order. For a triangle
T = {x<y<z}, write u(T)=yz for its upper edge. Given a finite family A
of distinct triangles, let L_x(A) have edge yz for each T in A with
minimum x (its vertices are the endpoints occurring in those edges).
Write r(A) for the sum, over x, of |V(L_x(A))|-number of components
of L_x(A), taking zero on an empty link. Thus r(A) is the rank of the
direct sum of the link-incidence matrices, over any field. For each
edge e of G fix an arbitrary nonnegative finite integer d(e).
Let U(A)={u(T): T in A}, and put

    D(A) = |A| - r(A) - sum_{e in U(A)} d(e).
    delta(A) = max_{B subset A} D(B).

The empty family has defect zero. Call A deficient when D(A)>0.

Fix any prime field F, including Q in characteristic zero. Introduce
algebraically independent variables X_{T,j} for every triangle T and
1<=j<=d(u(T)); take the rational function field K over F on these
variables. All vector spaces here use finite support. The row space is
the direct sum of one spoke row for every increasing edge and d(e)
separate upper rows (e,j) for every edge e. The column b_T for x<y<z is

    l_T + sum_{1<=j<=d(yz)} X_{T,j} e_{yz,j},

where l_T has entries +1 at xy and -1 at xz in the spoke rows. The
spoke rows for distinct least vertices are disjoint. Their incidence
ranks are r(A) by the spanning-forest calculation, in every
characteristic.

The rank of these columns on A is exactly |A|-delta(A). More
explicitly a finite family is independent iff it can be partitioned
into a family whose links at every least vertex are forests and a
family with at most d(e) faces having upper edge e, for every e.

Proof. For each T give it a set of candidate vectors consisting of
l_T and the d(u(T)) upper coordinate basis vectors. Independent
representatives of any subfamily B exist exactly when that subfamily
can be partitioned as stated: the independent representatives from
the spoke summand are precisely a forest in each separate link, and
upper representatives must occupy distinct slots. The dimension of
the span of all candidates for B is exactly r(B)+sum_{e in U(B)} d(e),
since the two summands are disjoint.

The vector-space Hall lemma says that independent representatives of
a finite indexed family of finite sets of vectors exist iff the span
of the union of any subfamily has dimension at least the number of
sets in it. For completeness, induct on that number. If a proper
nonempty subfamily is tight, select its independent representatives
first and quotient by their span; the dimension condition for the
remaining sets in the quotient follows by adjoining the tight
subfamily. Lift the selected representatives back. Otherwise, pick
a nonzero representative of the last set and quotient by its line:
every nonempty proper subfamily loses at most one dimension and
retains the required lower bound. The singleton and empty cases
are immediate.

Apply the lemma after adjoining delta(A) independent dummy basis
vectors in a new direct summand to every candidate set. The dimension
conditions hold by definition of delta. There are independent
representatives of all A, of which at most delta(A) are dummy.
The remaining independent representatives give a partition on at
least |A|-delta(A) faces. Conversely for any independent selection,
at most r(B)+sum d(e) faces of any B can be selected, and at most
|A\\B| outside B. This gives the matching upper bound.

Finally, for any independent selection of representatives, take a
nonzero square minor on those representative columns. In the same
minor of the generic columns, expand by multilinearity, choosing
either the constant spoke vector or one variable upper vector for
each column. The monomial of the selected choices has the selected
nonzero determinant as coefficient. Distinct choices have distinct
monomials, since every variable identifies its own face and slot.
Thus the generic minor is nonzero; no assumption of independent
variables shared among distinct faces is needed or made. Conversely
all columns on B lie in its candidate span, so the bound from each
B also bounds generic rank. This proves the formula over all
characteristics. Zero capacity is allowed.

## 2. Countable splitting and the small-kernel criterion

This argument also applies to a prescribed family of triangle
constraints, not necessarily the full triangle set of a graph.
Suppose there is no deficient finite subfamily. For each finite
family A, its faces can be partitioned into link forests and
capacity-bounded upper assignments by Section 1. These are finite
choices per face: choose spoke or one of its finitely many slots.
The conditions that there be no finite link cycle among spoke faces
and no two faces assigned the same upper slot are finite constraints.
Product compactness gives a single partition/assignment for the
whole family. Colour each increasing edge xy by the bit of y in a
proper bipartite colouring of the spoke-forest link at x, extending
arbitrarily to unused neighbours. Each spoke-assigned triangle has
unequal bits on its two spokes.

For the upper-assigned faces, initially label every edge e by d(e).
Within the class of label n, each upper-assigned triangle whose
three edges have that label can be split by joining its upper edge
to one of its spokes in a conflict graph on the edges of label n.
Every conflict edge is oriented from the upper edge of one such
triangle (choose one orientation if duplicates occur). Its
outdegree is at most n, because the upper edge was assigned at
most d(e)=n faces. Every finite induced subgraph therefore has
a vertex of degree at most 2n; finite greedy colouring followed
by compactness gives a proper (2n+1)-colouring. Combining the
capacity label, its conflict refinement and the initial bit
splits all triangle constraints. In particular if the full
triangle family has no deficiency, G is countably coverable.

Let h be the dimension of the generic matrix kernel on the full
triangle set, now allowing infinite cardinal dimension. A column
basis has exactly h omitted faces: the coordinate differences
between each omitted column and its finite basis expansion give
a kernel basis, as in GenericSectionOptimization.md. All finite
families of basis faces are independent and hence nondeficient.
For EVERY choice of one incident edge for each omitted face,
let R be the graph of these charged edges. The triangles of
G minus R lie in the basis, so this complement has a countable
triangle-free cover by the preceding argument. Thus G is countably
coverable iff R is, for every such choice. In particular if
h<=continuum, R has at most continuum many nonisolated vertices;
binary real codes and the least differing bit give a countable
bipartite edge cover of R. For a least-cardinality K4-free witness
of vertex size kappa, h must equal kappa, for every vertex order,
capacity function and characteristic. Otherwise R would have
fewer than kappa nonisolated vertices and be coverable by
minimality. The upper bound on h follows from the number of
triangles being at most kappa.

## 3. A stronger simultaneous finite configuration

Fix a nonempty inclusion-minimal deficient A, available by
Section 2 in every noncoverable graph and for every choice of
d(e). For every e in U(A), write m_e=|{T in A:u(T)=e}|.
Then m_e>d(e). Indeed if m_e<=d(e), deleting all those faces
decreases |A| by m_e and the upper capacity sum by d(e),
and cannot increase r. The smaller family would still be
deficient (the empty family has defect zero), a contradiction.

For each individual T in A, deletion does not change the
capacity sum: if its upper edge disappears then m_e=1, hence
d(e)=0. If deletion decreased r(A) by one, the deficiency
would also be unchanged, contradicting minimality. Thus
r(A minus {T})=r(A). By the graphic incidence rank formula
this means the link edge corresponding to T is not a bridge
in L_x(A), where x=min T. It is therefore on a finite simple
cycle in that very link. In a K4-free graph the link is
triangle-free and the cycle has length at least four.

The conclusion applies to EVERY face of the same A, not only
faces at the globally least vertex. At the same time every
upper edge in A has more than its individually prescribed
number of distinct lower third vertices in A. In a K4-free
graph those lower common neighbours are pairwise nonadjacent.
This strengthens the earlier ordered multiplicity and
least-vertex-link condition, without assuming any topological
interpretation of the perturbation matrix.

In every countable edge colouring of a hypothetical witness,
some one colour graph J is itself not countably coverable.
Otherwise combine countably many refinements. In that SAME J
the conclusion holds for every order and every nonnegative
finite capacity assignment. Moreover it holds in arbitrarily
many pairwise vertex-disjoint finite families: after choosing
fewer than continuum-successor such families, their union of
vertices has cardinal at most continuum. Removing that vertex
set preserves noncoverability, since the internal edges on
the removed vertices have a countable bipartite cover and the
crossing edges are bipartite. Transfinite recursion therefore
gives continuum-successor vertex-disjoint families, even
avoiding an initially specified set of at most continuum
vertices. For a least-cardinality witness of size kappa one
can instead recurse through kappa, since at each step the
deleted induced subgraph has fewer than kappa vertices and
is coverable by minimality. This argument also works when
kappa is singular; at a fixed ordinal below kappa the union
of that many finite sets has cardinal less than kappa.

## 4. Exact face-peeling reduction

On any triangle constraint family S, simultaneously delete
all faces whose upper edge has only finitely many faces in
S with that upper edge, and all faces whose edge in the link
at their least vertex is a bridge in that link of S. Repeat
at successors, intersect at limits, and stop when stationary.
The operator is monotone (membership in a finite cycle and
in an infinite upper book is preserved by adding faces).
A strict deletion consumes a different face, so the process
stabilizes before the successor cardinal of the original
family size (or at a finite stage for finite S).

Tag a removed face by the bridge reason if available, else
by the finite-upper-book reason. All bridge-tagged faces
form a forest in each least-vertex link: if some finite
cycle consisted of tagged faces, choose one of earliest
deletion rank; the entire cycle was still present at that
stage, contradicting its bridge tag. Each upper edge has
only one stage at which its remaining book is finite and
nonempty: all those faces disappear simultaneously. Hence
the number of upper-tagged faces charged to it is finite.
Choose d(e) to be that finite number (zero if none).
The removed triangle constraints have exactly the partition
and capacity-bounded assignment of Section 2. They can
therefore all be split by one countable edge colouring,
including through uncountably many deletion stages.

The original constraint family admits a countable splitter
iff the stationary family does: restriction is one direction;
take the pair of a splitter of the stationary constraints and
the splitter of the removed constraints for the other. The
stationary family is not asserted to equal all triangles of
its underlying edge graph. Its two properties are that every
face lies on a cycle in its own least-vertex link and that
every represented upper edge has infinitely many lower faces.
No positivity or converse from just these properties is
asserted.

For example the complete tripartite graph on three infinite
parts, ordered with all vertices of the first part before
the second and third, has both properties for its full face
family. Its three-part vertex colouring gives a finite
triangle-free edge cover, so the fixed point alone is not
a Ramsey construction. The actual infinite ZFC root remains open.

## Verification

The finite formula was also checked in this session against a
separate exhaustive search over forest subfamilies and bounded
upper-slot selections on all 1024 labelled five-vertex graphs
with three capacity patterns: zero, one, and the increasing
edge index modulo three. 3072 cases (2874 K4-free cases);
69 positive-defect cases, 92 inclusion-minimal deficient
families counted with multiplicity. The rank formula and both
minimality conditions had zero discrepancies. This is a finite
computational sanity check, not a verification of the infinite
theorem. The written proof above is the evidence for the latter.
No independent agent review, Lean kernel verification or root
submission is asserted.
