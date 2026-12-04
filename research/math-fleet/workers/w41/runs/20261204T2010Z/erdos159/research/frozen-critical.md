# Frozen maximum sets in alpha-critical C4-free graphs

## Status and exact boundary

The unrestricted nontrivial question remains **unresolved in this
investigation**. No theorem asserting connectivity of the single-swap graph
is used. A substantive partial result is proved below:

> A finite C4-free graph with at least one edge, all of whose edges are
> alpha-critical, has no frozen maximum independent set of size at most four.

Here a maximum independent set `I` is frozen if every vertex outside `I` has
at least two neighbors in `I`, equivalently if every external private fiber
is empty. The graph with no edges is an essential boundary exception:
`I=V(G)` is frozen vacuously, and the all-edges-critical condition is also
vacuous. This includes the empty graph and a single isolated vertex. These
cases are irrelevant to the hard counterexample regime but cannot be
omitted from an exact statement.

This note gives hand proofs and finite evidence only, with no Lean claim or
fixed-power conclusion for Erdős 159.

## 1. Critical-edge witnesses require at least three removed roots

Let `I` be a frozen maximum set of size `a`, and let `uv` be a critical edge
with `u in I` and `v outside I`. Criticality gives a set `J` of size `a+1`
whose only edge in the original graph is `uv`, with both endpoints in `J`.
No overlap optimization is needed here. Put

    A = I minus J,
    B = J minus (I union {v}),
    t = |A| = |B|.

Every support `N(b) intersect I` for `b in B` lies entirely in `A`, and has
at least two points because `I` is frozen. Distinct supports intersect in at
most one point by C4-freeness. Also `t <= a-1`, because `u in I intersect J`.

- If `t=0`, then `J=I union {v}`, so `v` has only the neighbor `u` in `I`,
  contrary to frozen status.
- If `t=1`, the single support cannot have at least two points inside `A`.
- If `t=2`, both supports must equal the two-point set `A`, contradicting
  intersection at most one.

Thus every such critical-edge witness has `t>=3`. If `a<=3`, this already
contradicts `t<=a-1`. A graph with an edge has some vertex outside an
independent `I`; frozen status then supplies a cross-edge, so no additional
connectedness or no-isolated-vertex assumption is needed for this argument.

## 2. The case a=4 forces an independent six-set

Suppose `a=4`. Every witness above has `t=3`, hence

    A = I minus {u}.

The three supports of `B` are all three two-element subsets of `A`. Indeed,
each has size at least two; a three-element support would intersect any
other support in at least two points, and the remaining two-element
supports must be distinct.

Every neighbor in `I` of `v` other than `u` lies in `A`, because `J` has
only the edge `uv`. There cannot be two such neighbors: their pair is the
support of some `b in B`, making `v,b` share two neighbors. As `I` is frozen,
there is at least one. Therefore **every outside vertex has exactly two
neighbors in I**, by applying this argument to any of its critical
cross-edges.

Write `b_pq` for an outside vertex with support `{p,q}` when it exists. It
is unique by C4 exclusion. Choose one outside vertex `b_uw`. Its critical
edge at `u` forces all three pair-vertices on `I minus {u}` to exist. Its
critical edge at `w` forces all three pair-vertices on `I minus {w}` to
exist. Together with `b_uw`, these are all six pairs of `I`. Since every
outside support has size two and no pair repeats, the entire outside set
consists of exactly these six vertices.

Now take any `b_pq`. The witness for the critical edge `p--b_pq` contains
all three pair-vertices on `I minus {p}`. Its only original edge is
`p--b_pq`, so `b_pq` is nonadjacent to all these three vertices. The witness
at `q` similarly makes it nonadjacent to all pair-vertices on
`I minus {q}`. Every other pair omits `p` or omits `q`, so these two
nonadjacency statements cover all five other outside vertices.

Thus the six outside vertices are independent, contradicting `alpha(G)=4`.
The argument uses criticality of **all cross-edges**. A single critical
edge, or the mere existence of some private-swap witnesses, is insufficient.

## 3. Quantifiers and single-swap connectivity

For an edge `uv`, criticality is equivalent to the existence of two maximum
sets differing only by `u <-> v`. This standard observation appears as
Observation 3.12 in Luis Felipe Vargas Beltrán's thesis, *Sum-of-Squares
Representations for Copositive Matrices and Independent Sets in Graphs*:
https://ir.cwi.nl/pub/33433/33433D.pdf (printed p.47, PDF p.55).

The observation says that every critical edge is represented by a swap
**somewhere**. It does not say that a fixed maximum set permits a swap, or
that the graph of all maximum sets under single swaps is connected. Neither
connectivity of a convex polytope's edge graph nor the critical-edge
equivalence supplies that missing implication: polytope adjacencies can
correspond to changes of more than one vertex. No such implication is
assumed in the partial theorem above.

## 4. Subdivision: a precise obstruction and a conditional lifting route

Uniformly replacing every edge of a nonbipartite graph by a three-edge path
cannot produce a frozen maximum set. On a path `u-x-y-v`, if both original
endpoints are selected then the unselected internal vertices are private
to their respective endpoints. If neither endpoint is selected, a maximum
set must select one internal vertex, and the other internal vertex is
private to it. Thus frozen status forces exactly one original endpoint of
every original edge to be selected, giving a bipartition of the original
graph. This rules out that construction family independently of criticality.

A different, conditional construction remains possible. Suppose an
alpha-critical graph already has a frozen maximum set `I` and its induced
outside graph is C4-free. Replace only each edge from `I` to its complement
by a length-three path. For `u in I`, `v outside`, on `u-x-y-v` add `y` to
the independent set. Then `x` has two selected neighbors, while `v` loses
the selected neighbor `u` and gains the selected neighbor `y`. All outside
support counts stay at least two. Each subdivision increases alpha by one,
so the enlarged set remains maximum. Every cycle meeting old `I` is
lengthened, and the outside graph had no C4, so the result is C4-free.

The criticality assertion in this construction needs care. Subdividing the
edge of K2 gives P4, which is not alpha-critical. In the present frozen
setting, the endpoint `v` has another old neighbor `w != u`. Criticality of
`vw` supplies a maximum independent set avoiding both `u,v`: take the
endpoint-`w` maximum set from a `vw` witness. Its common part avoids `u`
because the other endpoint choice contains `v`. That avoiding set, together
with `x,y`, certifies criticality of the new middle edge after it is deleted.
The two outer new edges use the old `uv` witness, and each other edge uses
its old critical witness plus one suitable internal vertex. Thus all edges
remain critical in this **conditional frozen-set construction**.

No initial graph satisfying this route's hypotheses was found in the
bounded checks. It is a reduction for finding a counterexample, not one.

## 5. Targeted finite evidence, with its limits

The checker `frozen_critical_check.py` independently verifies all 42
nontrivial graph6 examples in C. E. Larson's own catalog of alpha-critical
graphs through nine vertices:
https://independencenumber.wordpress.com/2014/09/21/alpha-critical-graphs/.
Each listed graph is checked edge by edge for criticality, and every maximum
independent set is inspected. None is frozen. Two of these 42 graphs are
C4-free. This is a check of the displayed catalog, not an independent proof
that its list is complete, and not evidence for an unrestricted theorem.

A separate targeted construction has five anchors and one outside vertex
for each of their ten pairs. Partition the pairs into the pentagon edges
`A_i={i,i+1}` and diagonals `B_i={i,i+2}` modulo five. The outside graph is
the ten-cycle with order

    A_0, B_0, A_2, B_1, A_4, B_2, A_1, B_3, A_3, B_4.

Every outside vertex is joined to its two anchor points. The checker verifies
C4-freeness, independence number five, six maximum sets, and that **all six
are frozen**. But **no edge is critical**, so this is not a counterexample
to the focused question. This explicitly separates abundant frozen sets
from the all-edges-critical hypothesis.

All 1,024 subgraphs of the specified outside ten-cycle, with the anchor
incidences held fixed, were checked. Only 31 preserve alpha five; none makes
all 20 cross-edges critical (the maximum is 15). In addition, 300 seeded
edge-minimal trims of the full fifteen-vertex graph were inspected; none
has a frozen maximum set. The source hashes, exact graph, counts, and seed
are recorded in `frozen-critical-check.json`. These checks exclude only the
stated finite construction families.

An additional bounded exploratory search used 2,500 seeded general graphs
of orders 10--24, removed noncritical edges while preserving alpha, and
checked all maximum sets of the resulting critical graphs. No frozen set
or disconnected single-swap graph was observed. That broader exploratory
absence is not part of the small hash-bound checker receipt and supplies
no theorem; it is recorded only to avoid repeating the same search. The
search used seed `159241` and densities `0.2,0.35,0.5,0.65,0.8` cyclically.

The two explicit diagrams in Oliver Krüger's MathOverflow answer were also
inspected and their adjacency lists transcribed into the checker:
https://mathoverflow.net/questions/121575/disjoint-maximum-independent-sets-in-alpha-critical-graphs/121673.
Both are C4-free, alpha-critical, have ten vertices and alpha four. They
have respectively 17 and 15 maximum sets; both have private-root counts
`{2,3,4}` and connected single-swap graphs. The displayed set
`{1,4,7,9}` has three private roots and its complement induces a graph with
alpha three. Thus these examples refute the different disjoint-maximum-set
property discussed in that answer, but neither is a frozen-set counterexample.
The exact reconstructed edge lists are preserved in the checker output.

The unrestricted question remains open here. Any nontrivial counterexample
must have `alpha>=5` by §§1--2. Proving a nonempty private fiber for larger
alpha, even if true, would still be weaker than the private-root mass bound
required to close the original Ramsey problem.
