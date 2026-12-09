# W868 all-centre link cuts: scoped review and multiway strengthening

2026-12-09. Input: W868's original AllCentreLinkCuts.md at
b60b5a7fe81a97fc6d73fa00ae859d69682a7d0f. This is a supporting mathematical
review, not independent review of the registered root statement, not a
Lean receipt, and not a solution of Erdős 595. Original theorem and
construction credit remains with W868 and its cited sources.

## Review of the pinned argument

1. Endpoint overlap: in the conflict graph on graph edges, a centred
   conflict uses two edges incident with its centre. Summing the induced
   link bounds over centres charges each edge xy exactly at x and y.
   An edge-tagged conflict is charged once at its responsible edge.
   The common integer budget label n bounds every finite induced graph
   by n times its vertex count, so a vertex of degree at most 2n exists
   in every nonempty induced graph. Finite greedy colouring and finite
   colouring compactness give the stated countable palette. No countable
   product of palettes is needed.
2. Generic rank: the disjoint incidence copies and slot rows give exactly
   the stated candidate span dimension. The vector Hall proof in the
   pinned OrderedLinkForestDefect.md works by a proper tight subfamily
   or by quotienting by one chosen nonzero vector; dummy vectors give the
   maximum-defect formula. The distinct face-candidate variables ensure
   each representative determinant is the coefficient of its unique
   monomial, including in characteristic two. Infinite compactness
   requires only finite choices per face and finite forbidden cycles
   or repeated slots. The finite minimal-deficiency deletions preserve
   or increase defect as claimed. Rank computed on a fixed link vertex
   set is unchanged by including isolated vertices.
3. Transfinite argument: a survivor in a smaller family survives in a
   larger family, by restricting a cut to the smaller link. At the
   first finite nonempty book all its faces disappear, so its total
   book tags are finite. In a finite induced graph of centre tags the
   earliest ordinal witnesses a small cut crossing a chosen edge;
   all other induced tagged edges were present at that ordinal,
   including ties. Induction on both sides gives the exact density
   bound. The endpoint overlap argument applies to all removed faces
   at once. Stabilization and maximality are valid also at singular
   cardinals. No inference about countably many restricted orders
   follows. The small-kernel argument for the full triangle family is
   valid: use disjoint palettes on charged edges and their complement.
   For a prescribed subfamily, interpret coverability relative to
   that family, not all triangles of the ambient graph.
4. The private-tip construction and the complete infinite tripartite
   fixed point are correct for the stated intrinsic criterion. They
   distinguish it from ordinary book peeling and from existence of
   a nonsplittable graph.

No defect found in the stated four mathematical components. The
following exact partition strengthening is separate new work. The
current W868 AllCentreVertexSeparators.md uses another (vertex-separator)
test with a larger density budget; no claim of priority over that
test or of implication at identical thresholds is made.

## Multiway quotient lemma (finite loopless multigraphs)

Let Q be connected on t >= 2 vertices, with m <= k(t-1), k a positive
integer. Parallel edges count with multiplicity. There is a coarsening
of its vertex partition to s >= 2 nonempty blocks whose crossing
multigraph R satisfies
    |E(R[U])| <= k(|U|-1)
for every nonempty vertex subset U of R.

Proof. If a nonempty U violates this inequality, contract all of U to
one vertex and discard loops. Such U has at least two vertices and is
proper, since the full graph satisfies the bound. The new graph is
connected; t' = t-|U|+1 >= 2 and
    m' = m-|E(Q[U])| < k(t-1)-k(|U|-1) = k(t'-1).
Thus the global bound persists and the number of vertices decreases.
Repeat until no violation. The final connected quotient has at least
one edge. All its edges are original crossing edges, and the final
blocks are unions of the original vertices. No assumption about
connectedness inside a contracted block is required.

## Stronger intrinsic peeling at the same density budget

Fix the original positive finite k(x). For a connected component of
a link L_x(A), allow a finite partition into t >= 2 nonempty parts.
Its crossing multigraph has these parts as vertices and one edge for
each crossing link edge; thus it is connected. Call the partition
sparse if every nonempty subset U of its parts induces at most
k(x)(|U|-1) crossing edges. In particular it has finitely many crossing
edges. Delete a face when any of its three opposite link edges crosses
such a sparse partition, or any of its three edges has a finite
nonempty book. Simultaneously iterate the rule and intersect at limits.

The survival operator is monotone: a sparse partition witnessing
deletion in a larger link restricts to the smaller component of the
selected link edge. Discard empty parts. At least two parts remain,
and the crossing multigraph is a subgraph of the old quotient on
those parts, hence sparse. Book survival is monotone as before.
The process stabilizes and gives the greatest fixed family.

For the deleted faces use exactly one responsible vertex/partition
or edge/book, with the first deletion ordinal, as in the original.
Book tags at each edge are finite. Fix a centre x and a finite
nonempty set W of vertices in its tagged link. We prove by induction
on |W| that there are at most k(x)(|W|-1) tagged edges induced by W.
If there is an edge, take one with earliest deletion ordinal. Let H
be its witnessing link component at that stage and let P be the
witnessing sparse partition of H. All induced tagged edges were
present at this stage. There are no edges then between H and its
complement. Partition W into its nonempty intersections with parts
of P, and one additional part W outside H if nonempty (including
vertices absent at that stage). At least two of the P-parts meet W.
Let a be the number of occupied P-parts, b the total number of parts
of W, so b >= a >= 2. The induced tagged crossing edges are a subset
of the witness quotient on its a occupied parts. There are at most
k(x)(a-1) <= k(x)(b-1) of them. Each part is a proper subset of W.
Induction on every part, followed by summing crossing edges, gives
    k(x)(|W|-b)+k(x)(b-1) = k(x)(|W|-1).
This preserves the original exact centre budget, not a larger
multiple of it. The endpoint-overlap splitting lemma now supplies
one countable splitter of all deleted faces. Combining with a
splitter of the stationary family proves exact equivalence.

At stationarity, EVERY finite partition of EVERY nontrivial connected
link component into t >= 2 parts must have strictly more than
k(x)(t-1) crossing edges (or infinitely many). Indeed, a violating
partition has a connected finite quotient with m <= k(x)(t-1).
The finite quotient lemma yields a coarsening whose nonempty crossing
set is sparse and thus removable. Conversely a sparse partition
would violate the strict inequality. This establishes the exact
fixed point characterization, without using an infinite spanning
tree packing theorem.

Strictness at fixed k: the finite link K_(3,3) has minimum nontrivial
cut size 3. For k=2 the old cut rule cannot remove a link edge, but
the singleton partition has t=6 and m=9 <= 10. It is itself sparse:
for a,b <= 3, a+b >= 1, ab <= 2(a+b-1). Thus all its edges are
removable by the new local rule. This is a local link comparison,
not a full graph counterexample to the old stationary criterion.

## Finite minimal-deficiency consequences

For an inclusion-minimal deficient A in the original rank formula,
D(A)=1: deleting any face decreases its count by one and cannot
increase any subtracted rank or capacity, so D(A)-1 <= D(A minus T)
<= 0. It follows from the original exact rank formula that A is a
generic column-matroid circuit, of rank |A|-1, and every proper
subset is independent.

If a connected link component is partitioned into t nonempty parts
and m <= k(x)(t-1) edges cross, delete those m faces. The rank of
that link drops by at least t-1 (even if parts themselves disconnect);
all other rank and capacity terms cannot increase. The smaller
family has defect at least D(A)-m+k(x)(t-1)>0, a contradiction.
Hence the same strict multiway inequalities hold in every component
of the SAME finite minimal deficient family. Removing any one link
edge still leaves at least k(x)(t-1) crossing edges for every partition,
so the finite Nash-Williams–Tutte spanning-tree packing criterion
gives k(x) edge-disjoint spanning trees after any single edge
deletion. This is only a finite packing statement. It applies
simultaneously at all three centres of each face of A; the book
bounds are the original ones. No conclusion about the root existence
question follows.

The multiway and vertex-separator peeling tests can also be used
together: tag each face with one reason, and apply the respective
density argument to the corresponding subgraph of centre tags.
Add the two bounds before invoking endpoint overlap. This proves
the joint splittability equivalence at the sum of their finite
density budgets; it does not assert the smaller budget for the
joint rule.

## Exact finite regression

The accompanying verify.mjs enumerates connected loopless multigraphs
on 2..4 labelled vertices with multiplicities 0,1,2 and connected
simple graphs on 5 labelled vertices, for k=1,2,3. It checks the
contraction invariant, terminal induced-subset inequalities, and
the minimum cut and sparsity of K_(3,3). Observed totals:
4122 connected graph/threshold pairs, 2556 weak global bounds,
36 proper contractions, 63061 induced-subset checks, no failures.
These are regression checks of the finite lemma, not a substitute
for the proof or a Lean kernel receipt. Owner integration and
independent review of the new extension are required.
