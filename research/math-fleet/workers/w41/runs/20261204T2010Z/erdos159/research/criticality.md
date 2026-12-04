# Edge criticality and minimal-counterexample exchanges

Status: hand-proved structural reductions and an exact small-example check.
This is not a Lean-verified result, a new asymptotic bound, or a solution of
Erdős 159. The prior global-exchange, coupled-counting, and skeptic notes were
read first. In particular, no bounded-support cutoff or logarithmic estimate
is promoted to a fixed power gain here.

Write `n = |V(G)|`, `a = alpha(G)`. An edge `uv` is alpha-critical if deleting
it increases the independence number; a graph is alpha-critical if all its
edges are. This is unrelated to chromatic-critical graphs or to the separate
notion of a critical independent set defined by a neighborhood deficiency.
These are standard definitions. For source context, see Bruyère and Mélot,
*Fibonacci Index and Stability Number of Graphs: a Polyhedral Study*, §2.2,
https://arxiv.org/abs/0811.1449 (PDF §2.2 includes the vertex-deletion identities
below). The arguments used here are supplied explicitly.

## 1. Exactly which normalizations are available

### Edge-minimal reduction, preserving both n and a

Among the spanning subgraphs of any fixed finite C4-free graph `G` that have
independence number exactly `a`, choose one with the fewest edges, called `H`.
It is C4-free, has the same vertex set and independence number, and every
edge is alpha-critical. Indeed, deleting an edge preserves C4-freeness and
cannot decrease alpha. If alpha stayed `a`, minimality would be violated.
Deleting a single edge increases alpha by at most one: discard one of its
endpoints from any new independent set. Thus for every edge `uv` of `H`,

    alpha(H - uv) = a + 1.                              (1)

Any violated inequality depending only on `n,a` is preserved by this
reduction. It is therefore legitimate in a hypothetical counterexample.

### Connected minimal counterexamples and their exact expansion

Fix a nondecreasing function `F : N -> R` with `F(0) >= 0`, assumed
superadditive: `F(x)+F(y) <= F(x+y)`. For example, `F(a)=C a^p`, with
`C>0` and `1<=p<2`, has these properties. Suppose some C4-free graph violates
`n <= F(alpha(G))`. Choose a counterexample of minimum order, and then
minimize its edge count while keeping that order and independence number.

This selected graph is connected: otherwise each smaller component obeys
the bound, and summing the component inequalities and superadditivity gives
the bound for the whole graph. It is alpha-critical by the spanning
reduction above; disconnecting during edge deletion cannot evade the same
minimal-order argument.

For every nonempty independent set `J` of size `t`, the induced graph outside
the closed neighborhood `N[J]` has independence number at most `a-t` and has
smaller order. Consequently

    |N[J]| >= n - F(a-t) > F(a) - F(a-t).                (2)

In particular

    d(v)+1 > F(a)-F(a-1)                                (3)

for every vertex. For `F(a)=C a^p` with `1<p<2`, this is a growing lower degree
requirement.
It excludes the odd-cycle obstruction below from a sufficiently large
minimal counterexample, but does not prove the desired bound. It must not be
silently dropped when making a claim specifically about hard counterexamples.

No vertex-critical assumption follows. In fact every nonisolated vertex of
an alpha-critical graph can be both included in and avoided by maximum
independent sets; hence `alpha(G-v)=a`, not `a-1`. If one instead starts only
from minimal order, a vertex with `alpha(G-v)=a-1` is impossible whenever
`F(a)-F(a-1)>=1`: the smaller-graph bound would give
`n <= 1+F(a-1) <= F(a)`.

### Saturation is a different normalization

Adding edges until a C4-free graph is edge-maximal preserves its order and
can only reduce alpha. Thus it preserves any counterexample to a
nondecreasing `F`. Every nonedge then has a three-edge path between its
endpoints, because adding that edge must complete a C4.

This does not authorize imposing edge-maximal C4 saturation and edge-minimal
alpha-criticality simultaneously. Neither operation preserves the other's
property. Concrete checks below exhibit alpha-critical C4-free graphs that
are not saturated, and saturated C4-free graphs that are not alpha-critical.

## 2. What a critical edge supplies, with exact quantifiers

Let `uv` be critical. A maximum independent set of `G-uv` has size `a+1` and
must contain both endpoints: otherwise it would already be independent in
`G`. Call this set `J`. Its only edge in `G` is `uv`. Thus

    J minus {v},  J minus {u}

are maximum independent sets of `G`. In the first, `v` is an external private
neighbor of `u`; in the second, `u` is private to `v`. The maximum set depends
on the edge. This is an existential statement for each edge, not simultaneous
private representatives for every root in one fixed maximum set.

Removing both endpoints from `J` also proves the exact identity

    alpha(G - (N[u] union N[v])) = a-1.                 (4)

The reverse inequality follows by adjoining `u` to any independent set in
that induced subgraph. If `G` is C4-free, adjacent vertices have at most one
common neighbor and

    |N[u] union N[v]| = d(u)+d(v)-codeg(u,v),
    codeg(u,v) <= 1.

These exact identities do not themselves improve (2) to a fixed power bound.

For completeness, a connected alpha-critical graph with at least three
vertices has no cut vertex. If deleting `v` leaves components `H_i`, put
`a_i=alpha(H_i)` and `b_i=alpha(H_i-N(v))`. The maximum sets both containing
and avoiding `v` give `sum a_i = 1+sum b_i = a`, so exactly one component has
`a_i-b_i=1` and the rest have difference zero. For an edge from `v` into a
zero-difference component, deleting it cannot produce an `(a+1)`-set:
sets avoiding `v` are unchanged, while a set containing `v` has at most
`a_i` vertices in that component and at most `b_j` in every other component,
still totaling at most `a`. This contradicts criticality. This elementary
connectivity fact adds no asymptotic independence estimate.

## 3. A minimum critical-edge witness gives a tight-set restriction

Fix a maximum independent set `I`, an edge `uv` with `u in I`, `v outside I`,
and a critical-edge witness `J` of size `a+1`. Choose `J` to maximize
`|I intersect J|` among witnesses for this edge. Define

    A = I minus J,
    B = J minus (I union {v}),
    K = N(v) intersect A.

Then `|A|=|B|=:t`. Both sets are independent. All neighbors in `I` of a
vertex of `B` lie in `A`, and every original I-neighbor of `v` except `u`
lies in `A`. Thus `K=(N(v) intersect I) minus {u}`. The set
`(I minus A) union B = J minus {v}` is another maximum independent set.

Form the bipartite exchange graph between `A` and `B`, using edges of `G`.
For every `X subset A`,

    |N_B(X)| >= |X|.                                   (5)

Otherwise replacing `N_B(X)` by `X` in `J minus {v}` enlarges that maximum
set. Hall's theorem therefore supplies a perfect matching between `A,B`.

The choice of witness supplies the additional exact restriction

    nonempty X subset A and |N_B(X)|=|X|
       imply X intersects K.                          (6)

Indeed, if `X` misses `K`, replace `N_B(X)` by `X` inside `J` itself. The
new set still has size `a+1` and its only edge is `uv`: edges to the remaining
`B` were removed by the definition of `N_B(X)`, edges to `I intersect J` are
excluded by independence of `I`, and edges to `v` are excluded by `X cap K`
being empty. The new witness has strictly larger intersection with `I`, a
contradiction.

Equivalently, fix a perfect matching `a -> b_a` and orient an auxiliary arc
`a -> a'` when `a != a'` and `a` is adjacent to `b_{a'}`. Every vertex of
this digraph reaches `K`: a nonempty reachable set disjoint from `K` would
have all its B-neighbors matched inside itself, contradicting (6). Every
sink strongly connected component therefore meets `K`. If `G` is C4-free,
this auxiliary digraph has no directed 2-cycle, since such a cycle together
with the matching edges would be a C4 in `G`.

This is a restriction on a minimum critical-edge exchange witness, not on an
arbitrary neutral exchange. No bound on the witness size, number of sink
components, or zero-private roots follows here. A missing structural theorem
would have to turn (2), (5), (6), and C4-freeness into a quantitative gain.

## 4. Exact obstruction to simultaneous private roots

For every `k>=3`, the odd cycle `C_(2k+1)` is C4-free and alpha-critical,
with `a=k`. Deleting any edge leaves a path on `2k+1` vertices, whose
independence number is `k+1`.

Every maximum independent set `I` has exactly two roots with external
private neighbors and `k-2` roots without them. To see this, list the `k`
gaps between consecutive chosen vertices around the cycle. Each gap has at
least one unchosen vertex, and there are only `k+1` unchosen vertices total.
Exactly one gap has two unchosen vertices and all others have one. The two
unchosen vertices in the double gap are the only private vertices; their
two roots are distinct. All remaining outside vertices have support size two.

Thus even connected, 2-connected, C4-free, alpha-critical graphs can have an
arbitrarily large zero-private fraction in **every** maximum set. This
refutes obtaining the all-private hypothesis, or a positive fixed fraction
of private roots, from edge-criticality alone. It does not refute a statement
that also retains the growing minimum-degree condition (3), and it does not
refute Erdős 159: these cycles have linear independence number.

In particular `C7` is critical but not C4-saturated: adding the chord `0--2`
creates no C4 and leaves alpha equal to three. Conversely, the friendship
graph consisting of three triangles sharing one center is C4-free and
C4-saturated. Any missing edge joins leaves from different triangles, and
the leaf's partner, the center, and the other leaf form a three-edge path.
It has alpha three, and deleting a center-to-leaf edge does not increase
alpha. Therefore it is not alpha-critical.

## 5. Finite checks and next obligation

`criticality_check.py` checks the odd cycles, the two normalization
counterexamples, and the all-edges-length-three subdivision of K4. It
enumerates maximum sets exactly by bitmask recursion, tests critical edges
directly, and checks (4)--(6) for maximum-overlap witnesses on these examples.
The resulting JSON records coverage and binds the script hash. These checks
are evidence for finite constructions and indexing, not a Lean certificate.

The completed run passed on Python 3.12.16 in 0.054 seconds. Its ten examples
were `C5,C7,C9,C11,C13,C15,C17`, `C7` with chord `0--2`, the three-triangle
friendship graph, and the length-three subdivision of every K4 edge. It
checked 1,632 minimum-exchange witnesses and 19,398 witness subsets. The
script SHA-256 is
`c4ccac77a01711bfde47da75db2c79fd12fcaccae85401815160b0211bf882ec`.

Run from the workspace root:

```sh
python math-work/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/criticality_check.py --output math-work/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/criticality-check.json
```

The useful formal target is the critical-edge witness API and consequence
(6) of maximizing overlap. The outstanding research goal remains an estimate
for hard counterexamples with their derived expansion retained. Neither
criticality alone nor mixing incompatible saturation assumptions closes that
gap.
