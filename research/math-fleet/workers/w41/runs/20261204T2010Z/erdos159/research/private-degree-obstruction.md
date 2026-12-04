# Positive-root degrees: a local theorem and exact critical trims

## Status and question

The proposed route is to find absolute constants `K` and `0<=beta<1` such
that a nontrivial alpha-critical C4-free graph has a primary-private-optimal
maximum independent set containing a positive-private root of degree at
most `K alpha^beta`. This note does not prove that route or the original
Ramsey theorem. It proves a pointwise exchange inequality, excludes a
natural subdivision family from supplying counterexamples, and gives three
new exact finite edge-critical trims with complete independence certificates.

All mathematical statements below are hand arguments. The finite graph
results use integer-only executable certificates and exact enumeration, not
Lean. No approximate independence number, floating solver bound, or bare
solver success is used to certify a deletion.

## 1. Why the proposed degree estimate is a major missing statement

Suppose the proposed estimate held. Choose `C>K+1` and a minimum-order
counterexample to `n<=C a^(1+beta)`, then perform the legitimate
alpha-critical spanning reduction. It is connected and has an edge; the
edgeless cases already obey the inequality. Its chosen positive root `v`
would satisfy

`deg(v)+1 > C(a^(1+beta)-(a-1)^(1+beta)) >= C a^beta`.

The last inequality holds for `a>=1`, `beta>=0`: divide by `a^(1+beta)` and
use `(1-1/a)^(1+beta)<=1-1/a`. But
`deg(v)+1 <= K a^beta+1 <= (K+1)a^beta`, a contradiction. Thus the degree
route would establish a fixed exponent improvement. It cannot be inserted
as an innocuous normalization.

There is also a necessary exponent restriction. The known lower bound
`r(C4,t)=Omega(t^(3/2)/log t)` implies that a universal estimate of this
kind cannot have `beta<1/2`. Otherwise the preceding argument would give
`r(C4,t)=O(t^(1+beta))`, contradicting that lower bound. Equivalently, for
every `beta<1/2` and every constant `K`, a sufficiently large lower-bound
example admits a minimum-order and then edge-minimal counterexample to
`n<=C a^(1+beta)` with `C>K+1`; its expansion makes **every** vertex have
degree greater than `K a^beta`. This rules out constant-degree shortcuts as
well. The lower bound is literature input, not a new result here; see
Verstraete, *Recent progress in Ramsey Theory*, §1.2:
https://arxiv.org/html/2503.22094v2

For completeness, a non-edgeless minimum-order counterexample also obeys

`F(a)<n<=F(a)+1`.

Delete a vertex outside a fixed maximum independent set `I`. The remaining
graph still has independence number `a`, so minimality gives `n-1<=F(a)`.
This exact upper bound is available when combining the preceding note's
expansion and exchange boundary inequalities. It supplies no missing upper
bound on a positive root's degree.

## 2. A pointwise bound for low-degree neighbors

Let `I` be a maximum independent set chosen to maximize the number of
nonempty private fibers. Use `J`, `Z`, `P_v`, and chosen representatives
`p_v in P_v` as in `lex-private.md`. Let `R` be the graph induced by those
representatives, with its vertices indexed by `J`.

For `v in J`, let `ell_v` count its nonprivate neighbors whose graph degree
is at most two. Let `h_v` count its nonprivate neighbors whose degree is at
least three. Then, for **every** choice of private representatives,

`ell_v <= deg_R(v)`,                                        (D1)

and consequently

`deg_G(v) <= deg_G(p_v)+h_v`.                               (D2)

### Proof of the pointwise budget

Every neighbor `q` counted by `ell_v` lies outside `I`. It is not private
at `v`, so its degree bound forces its support to be exactly `{v,w}` for
some other root `w in I`. Its only neighbors are these two roots, so it
avoids `p_v` and also `p_w` whenever `w` is positive. Distinct such `q`
give distinct `w`: otherwise they and `v,w` form a C4.

If `w in J`, the vertices `q,p_v,p_w` would augment `I` by replacing `v,w`
unless `p_v p_w` is an edge. Thus this `w` is a neighbor of `v` in `R`.
Moreover, after the private swap `v -> p_v`, the vertex `q` becomes a
private neighbor of `w`. Therefore `w` is excluded from the **actual** loss
set, including when its old private vertex is destroyed by the swap.

If `w in Z`, then `q` supplies an actual positivity gain after that swap.
The exact primary-optimality balance gives `number of these zero roots <=
|Gain(v,p_v)| <= |Loss(v,p_v)|`. Every actual loss is a distinct neighbor
of `v` in the representative graph, and none of the positive `w` just
counted can be such a loss. Adding the two disjoint portions proves (D1).

Finally `p_v` is adjacent to `v` and to all other members of its private
fiber, since the fiber is a clique. These `|P_v|` neighbors are outside the
representative set. Hence

`deg_R(v) <= deg_G(p_v)-|P_v|`.

The partition of the neighbors of `v` gives
`deg_G(v)=|P_v|+ell_v+h_v`, proving (D2). This proves a local version of
the orientation-exclusion mechanism, without assuming that a higher-support
vertex is an eligible one-swap gain.

### Structural corollary

If a positive root `v` has degree at least three, it has a neighbor of
degree at least three. Indeed, if all its neighbors had degree at most two,
then `h_v=0` and `deg_G(p_v)<=2`, contradicting (D2).

In particular, if the vertices of degree at least three form an independent
set in `G`, **every positive-private root in every primary optimum has
degree at most two**. For a nontrivial alpha-critical graph the primary
optimum has at least one positive root, by a critical-edge witness, so this
is not vacuous in that setting.

This excludes the family obtained by replacing every edge of a base graph
by a path of length at least two: all newly inserted vertices have degree
two, and no original vertices remain adjacent. In particular, complete odd
subdivisions with all replacement paths of length at least three cannot
be counterexamples to the proposed sublinear positive-root degree route.
This conclusion is stronger than merely finding one movable maximum set.

It does not control the hard regime where all degrees are large: then
`ell_v=0` and (D1) can be vacuous. A bound on the remaining high-degree
neighbors `h_v`, or a different structural argument inside their graph,
is still required.

## 3. Exact new polarity-graph trims

For primes `q=3,5,7`, take one normalized representative of each projective
point over `F_q`: `(1,x,y)`, `(0,1,x)`, and `(0,0,1)`. Join distinct points
when their dot product is zero. The checker directly verifies that each
resulting simple graph is C4-free. No criticality is assumed for the original
polarity graph.

For each original graph, its independence number is first established by
an independent-set witness and a complete integer branching certificate.
The edges are then considered in a fixed shuffled order, with seeds
159459, 159460, and 159461 respectively. An edge is deleted only after the
candidate graph receives a complete upper certificate showing unchanged
independence number. An edge is retained as critical only after an explicit
set of size `a+1` is found whose sole edge is the retained edge. Such a
witness stays valid when other edges are later deleted.

| q | Vertices | Exact alpha | Original edges | Final edges | Components | Minimum degree | Maximum degree |
| --- | ---: | ---: | ---: | ---: | --- | ---: | ---: |
| 3 | 13 | 5 | 24 | 16 | 11 and 2 | 1 | 4 |
| 5 | 31 | 10 | 90 | 67 | connected | 3 | 6 |
| 7 | 57 | 15 | 224 | 202 | connected | 4 | 8 |

**Every edge in each final graph is alpha-critical.** All accepted deletions
and every retained-edge witness are saved, together with the exact initial
and final edges and independence certificates. The original point coordinates
allow the starting graphs to be reconstructed independently.

All maximum independent sets of each final graph were then enumerated
exactly; primary optimality is global over that entire finite family.

| q | Maximum sets | Maximum private-root count | Primary-optimal sets | Best possible minimum degree of a positive root | Worst such minimum among primary optima |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 50 | 5 | 30 | 1 | 1 |
| 5 | 741 | 9 | 2 | 3 | 3 |
| 7 | 3,023 | 8 | 7 | 4 | 6 |

The connected `q=5` trim rules out an unconditional degree-at-most-two
conclusion for general alpha-critical C4-free graphs. The `q=7` trim also
separates quantifiers: some primary-optimal maximum set has a positive root
of minimum graph degree four, but another primary-optimal maximum set has
no positive root of degree below six. Thus it is false that **every** primary
optimum must contain a positive root of minimum graph degree, or even of
minimum degree plus one.

These are three specified finite examples, not an asymptotic family with
controlled independence numbers. They neither refute nor prove the proposed
existential estimate for some `1/2<=beta<1`. The 13-vertex trim is disconnected
and is explicitly not presented as a minimal hard counterexample.

## 4. Certificate format and replay

The search uses only integer adjacency bitsets. At a branch it splits
independent sets into those avoiding a selected vertex and those containing
it; the latter remove that vertex and all its neighbors. A leaf partitions
the remaining vertices into actual cliques of the original graph. An
independent set uses at most one member of each clique, so the number of
cliques is a rigorous upper bound for the remaining choices.

The saved binary trace determines every branch and leaf. The replay checks
the actual edges of every leaf clique, the disjoint cover of its current
candidate set, and the asserted upper bound. The separate independent-set
witness supplies the matching lower bound. This is an exact combinatorial
certificate, not a claim based on numerical optimality or an unchecked
search stopping condition.

`private_degree_obstruction_run.py` records the actual process receipt,
source hashes, Python version, command, timestamps, stdout, stderr, and
exit status. The completed run returned **PASS, exit zero, empty stderr**
in about 70.54 seconds. The limits were eight seconds per edge probe,
150 seconds per complete trim, and 45 seconds per private-profile
enumeration. No limit was reached and no edge or profile remained unresolved.

`private_degree_replay.py` is a separate implementation. It reconstructs
the original graphs, replays the entire deletion sequence against the exact
intermediate graph each time, checks all final critical-edge certificates,
and enumerates maximum sets with the opposite tie order. It then tests
(D1)-(D2) on every representative choice for every actual final primary
optimum. Its results include the complete primary-optimal sets, degree
distributions, and their private fibers. This is separate executable replay
by the same worker; independent human/agent review of the saved proof and
source remains a distinct gate.

The completed separate replay also returned **PASS, exit zero, empty stderr**
in about 20.47 seconds. It replayed 264,739 certificate nodes and checked all
285 final critical edges. Its opposite-order enumeration reproduced all
3,814 maximum sets and 39 primary optima across the three graphs. The new
pointwise inequalities passed 244 root/representative checks over all 43
representative choices. For the seven primary optima in the 57-vertex graph,
the distribution of minimum positive-root degrees is exactly: two sets
with degree four, four sets with degree five, and one set with degree six.

## 5. Remaining obstruction

The proposed sublinear degree estimate survives the finite tests for the
allowed exponent interval, but it is not established by them. The exact
recurrence and support concentration in `expansion-exchanges.md` continue
to leave mixed supports of sizes three through a growing power of `a`.
The local degree transport bound only replaces low-degree neighbors by an
actual representative-edge budget. It does not bound the surviving
high-degree-neighbor term, and it does not turn the minimum counterexample's
strict expansion into a contradiction.
