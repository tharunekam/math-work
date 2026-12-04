# Independent review of the global exchange estimate

Reviewer: fleet subagent `claims_audit`, worker `w41`, root target
`Erdos159.erdos_159`. Review completed 2026-12-04 at approximately 20:20 UTC.
This is a mathematical review, not a Lean execution receipt or a proof of
the root conjecture.

## Reviewed snapshots and verdict

The reviewed `global-exchanges.md` snapshot has SHA-256
`62c8395e1b90ccd448f6a86058ea725f12d6effa6348b9219d323b5aca1c15df`.
Sections 4–6 are correct with their stated maximum-independent-set and
non-induced C4 exclusion assumptions. The one degenerate-case wording
omission identified during review was corrected by the author: in (F),
when `a < r` the uniform stratum is empty and the whole vertex term is
zero. The current snapshot includes that convention.

The reviewed `C4PrivateExchange.lean` snapshot has SHA-256
`41b654a10f6f2a66214adfa3d4e2898b83ddea33daf907c89944416c71ea91af`.
Its mathematical argument and its explicit image-exclusion hypothesis
are correct. Lean compilation remains a separate checker obligation.

## 1. Exact exchange and averaging

Let `I` be a **maximum**, not merely maximal, independent set of cardinality
`a`, and let `B` be any outside family. For each `T ⊆ I`, put
`B(T) = {v ∈ B : N(v) ∩ I ⊆ T}`. Any independent set `J ⊆ B(T)` can replace
`T` inside `I`: the set `(I \ T) ∪ J` is independent and the two parts are
disjoint. Consequently `|J| ≤ |T|`.

For any finite graph, select one endpoint of each edge and remove the
union of those selected vertices. At most one vertex per edge has been
removed, and the remainder is independent. This proves
`alpha(F) ≥ |V(F)| − |E(F)|`, including when the right side is negative.
Applying it to the induced graph on `B(T)` gives exactly (D).

Retain each anchor independently with probability `p ∈ [0,1]`. A vertex
with support `S_v` is retained with probability `p^|S_v|`, and an edge `uv`
with probability `p^|S_u ∪ S_v|`. Linearity of expectation applies without
independence between different vertex or edge events. The expectation of
`|T|` is `ap`, proving (P). This argument also treats endpoints `p=0,1`
using the usual empty-product convention. For a maximum `I` in a nonempty
graph every outside support is nonempty, so no zero-support ambiguity is
needed in the application.

If both edge supports have size `r` and are disjoint, their union has size
`2r`; this is precisely the extra assumption needed for (U). C4-freeness
alone does not imply disjointness on edges. It implies overlap at most one,
and triangles can realize that overlap. The report correctly keeps these
facts separate.

For (F), fixing an `r`-element support leaves exactly
`choose(a-r,t-r)` choices of a `t`-element anchor set containing it. A
disjoint-support edge similarly contributes `choose(a-2r,t-2r)`.
Double-counting pairs of an eligible object and a `t`-element anchor set
proves (F). If `a < r`, the vertex family is empty; if `a < 2r`, the edge
family is empty. Those entire terms must be zero, avoiding binomial
coefficients with negative upper index. The corrected report states both
conventions explicitly.

## 2. Uniform stratum estimate and constants

For a C4-free graph on `m ≥ 1` vertices with degrees `d_v` and `e` edges,

`sum_v choose(d_v,2) ≤ choose(m,2)`

because an unordered pair has at most one common neighbour. Cauchy gives
`sum_v d_v^2 ≥ 4e^2/m`. These two inequalities imply
`4e^2 − 2em − m^2(m-1) ≤ 0`, whose nonnegative root is
`m(1 + sqrt(4m-3))/4`. In particular `e ≤ m^(3/2)`; the loose estimate
holds also at `m=1`, where `e=0`.

For `m>0` and integer `r≥1`, set `p=(2 sqrt(m))^(-1/r)`. Then
`0<p≤1`, `p^r=1/(2 sqrt(m))`, and (U) yields

`ap ≥ m/(2 sqrt(m)) − e/(4m) ≥ sqrt(m)/4`.

Dividing by positive `p` gives
`a ≥ (2^(1/r)/4) m^((r+1)/(2r))`. Thus the slightly stronger integer-power
conclusion is `m^(r+1) ≤ 2^(4r-2) a^(2r)`; the report's
`m^(r+1) ≤ (4a)^(2r)` is a valid relaxation. The case `m=0` is immediate
and does not use the choice of `p`. If `a=0` and `I` is maximum, the graph
has no vertices, so again all strata are empty. If `r>a`, the stratum is
empty. No nonempty exceptional stratum is lost.

## 3. General C4-free graphs and the conflict graph

The conflict graph must retain **only edges of the original graph** whose
supports intersect. It must not connect all pairs of intersecting
supports. The report's definition makes the correct choice.

Fix an outside vertex `v` in stratum `r` and an anchor `i ∈ S_v`. At most
one neighbour `w` of `v` can also be adjacent to `i`. Otherwise two distinct
such neighbours `w,w'` are distinct common neighbours of the distinct
vertices `v,i`, giving a C4. All four vertices are distinct: anchors lie
in `I`, outside vertices do not, and looplessness prevents a neighbour
from equalling `v`. Summing over the `r` anchors proves conflict degree
at most `r`. Counting a neighbour more than once would only weaken this
upper bound; in fact support uniqueness already limits overlap to one.

A greedy coloring of any finite graph of maximum degree `r` uses at most
`r+1` colors. A largest class `W` has cardinality at least `m_r/(r+1)`.
The induced original graph `G[W]` remains C4-free, and every one of its
edges has disjoint supports by the definition of the conflict coloring.
It is therefore a valid family for the uniform estimate. Raising the
nonnegative cardinality comparison to integer power `r+1` gives precisely

`m_r^(r+1) ≤ (r+1)^(r+1) (4a)^(2r)`.

In a triangle-free graph, an edge with a shared anchor would form a
triangle, so the coloring loss is absent. No independence of all of `W`
in the original graph is asserted or needed.

## 4. Cutoff calculation and actual scope

For `a≥1`, taking an `(r+1)`-st root gives
`m_r ≤ (r+1)(4a)^(2-2/(r+1))`. For `2≤r<R`, the coefficient is at most
`R` and the exponent is at most `2-2/R`; there are at most `R` terms.
Together with `m_1≤2a`, the low part is bounded by
`2a + R^2(4a)^(2-2/R)`.

Pair packing gives
`sum_r m_r r(r-1) ≤ a(a-1)`, so the part with `r≥R≥2` contributes at most
`a(a-1)/(R(R-1))`. This proves the displayed (L), including `R=2`, when
the intermediate low-stratum sum is empty.

If `R` is an absolute constant and all outside support sizes are bounded
by `R`, this yields the claimed fixed-power independence bound. That
support bound is an additional hypothesis, and the report does not
assume it for the root problem. For a growing cutoff near
`log(a)/(4 log log(a))`, the suppression
`(4a)^(-2/R)` is of order `(log a)^(-8)` while the prefactor is of order
`(log a/log log a)^2`. The low term is then smaller than the pair-packing
tail for sufficiently large `a`, and the stated
`O(a^2 (log log a/log a)^2)` estimate follows. Rounding the cutoff to an
integer changes no asymptotic conclusion; a finite initial range can be
absorbed into its constant.

This establishes no uniform positive exponent saving. Each fixed stratum
has one, but its exponent approaches two as the support size grows. No
step permits a fixed cutoff to be imposed in the unrestricted problem.

## 5. Representative-swap API review

Private representatives belonging to distinct roots in `T ⊆ I` are
distinct: a common representative would have two distinct neighbours in
`I`, contradicting its private-neighbour definition. They all lie
outside `I`, so `(I \ T)` and `T.image p` are disjoint and their union
has cardinality exactly `|I|`. The private support condition establishes
the absence of cross edges, and the explicit pairwise condition makes
the representatives independent. The support containment hypothesis for
`q` removes all edges from `q` to `I \ T`; the avoidance condition removes
its edges to the representatives.

The generic lemma additionally assumes `q ∉ T.image p`, which is necessary
to make its insertion increase cardinality. Nonadjacency alone would
not establish this, because vertices are nonadjacent to themselves in a
simple graph. The specialization assumes two distinct actual neighbours
of `q` in `I`, which excludes `q` from every private fibre and hence from
the representative image. This is stronger and safer than merely
requiring `|T|≥2` while only containing the support in `T`.

The resulting independent set has size `|I|+1`, contradicting maximum
size. This reasoning requires no C4-freeness. The Lean file correctly
separates it from the later C4-specific applications.

## 6. Checkpoint distinction

The accompanying finite-search receipt `skeptic_check_receipt.json` is
PASS with exit status zero, unchanged script SHA-256
`d939b5e6c62a58504cae9ab390d5a58dc139fb669747d690161337ac015d633a`,
172,037 C4-free labeled graphs, and 560,830 maximum independent sets.
It checks the separate private-fibre inequalities and counterexamples
in `skeptic.md`. It is not being repurposed as a computational execution
of the global-exchange script, which has its own receipt, or as a Lean
verification receipt. The review above is an independent mathematical
check of the displayed derivations and boundary cases.
