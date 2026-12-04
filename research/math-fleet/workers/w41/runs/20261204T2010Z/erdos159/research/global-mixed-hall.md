# Global Hall bounds using private representatives

Let `G` be a finite simple graph, `I` a maximum independent set, `J`
the roots in `I` having an outside private neighbor, and `Z=I\J`.
Write `j=|J|`, `z=|Z|`, and `a=j+z`. Fix one private neighbor `p_v`
for every `v∈J`. Thus `p_v` is outside `I` and its only neighbor in
`I` is `v`. The representatives are distinct. Let `H` be the graph on
`J` with edge `vw` precisely when `p_v` and `p_w` are adjacent.

These hand proofs use maximum cardinality and apply to every choice of
representatives. The global Hall restriction below works in any finite
simple graph. The estimate for uniform zero-support size uses C4-freeness.
The fixed-power inequality for Erdős 159 remains open in this packet.

## Matching into the remaining support roots

Take any independent family `K` of outside vertices that meet both `J`
and `Z`. More generally the same proof applies whenever every member of
`K` is distinct from every selected representative. Write
`S(q)=N(q)∩I`, `R_K=J∩⋃_{q∈K}S(q)`, and
`Z_K=Z∩⋃_{q∈K}S(q)`. Define `R_A,Z_A` the same way for subfamilies.

Fix `L⊆R_K` such that `H[L]` is independent and no vertex `p_v` with
`v∈L` is adjacent to any member of `K`. Then there is an injective map

`f : K → Z_K ∪ (R_K\L)` with `f(q)∈S(q)` for every `q∈K`.          (1)

To prove this, let `A⊆K` be arbitrary. Remove every root of `Z_A∪R_A`
from `I`. Insert all vertices of `A` and all `p_v` for `v∈R_A∩L`.
The remaining old roots avoid `A` by the definition of its support.
They avoid the inserted representatives because each representative's
unique old root was removed. The representatives are independent and
anticomplete to `A`, and `A` is independent. These three finite pieces
are disjoint. Maximum cardinality of `I` gives

`|A|+|R_A∩L| <= |Z_A|+|R_A|`.

Consequently `|A|<=|Z_A∪(R_A\L)|`. The right side is exactly the number
of neighbors of `A` in the bipartite incidence graph from `K` to
`Z_K∪(R_K\L)`. Hall's marriage theorem proves (1) simultaneously for
all members of `K`.

For any nonnegative weights `h(q)`, assign to each available root the
maximum weight among its incident members of `K`, using zero if it has no
such member. The matching immediately gives

`∑_{q∈K} h(q) <= ∑_{u∈Z_K∪(R_K\L)} max({h(q) : q∈K, u∈S(q)}∪{0})`. (2)

This compares actual incidences, so a large weight can be charged only to
a root adjacent to the corresponding vertex.

## The touched roots and the minimum vertex cover

Let `B_K={v∈R_K : p_v has a neighbor in K}`. The largest admissible `L`
has size `alpha(H[R_K\B_K])`. For a finite graph `F`, denote by
`tau(F)` its minimum vertex-cover size. The complement of an independent
set is a vertex cover, so `tau(F)=|V(F)|−alpha(F)`. Optimizing (1) gives

`|K| <= |Z_K| + |B_K| + tau(H[R_K\B_K])`.                         (3)

This is the least cardinal cost obtainable by choosing a single admissible
`L` in this exchange. It need not be the best possible bound on `|K|`.
The following two actual graphs show the two correction terms are
individually necessary.

Use vertices `0,...,6`, common edges
`03,04,14,15,25,26`, and one additional edge as specified below.
In both take `I={0,1,2}`, `J={0,2}`, `p_0=3`, `p_2=6`, and
`K={4,5}`. The two vertices of `K` are independent, both have zero
root `1`, and both avoid their own positive representative.

| Added edge | Structure | Touched roots | Minimum cover | Bound in (3) |
| --- | --- | ---: | ---: | ---: |
| `36` | Seven-cycle | 0 | 1 | `2=1+0+1` |
| `46` | Five-cycle with a two-vertex pendant path | 1 | 0 | `2=1+1+0` |

In the first graph the seven-cycle has independence number three. In the
second graph the five-cycle contributes at most two to an independent
set and the remaining edge `03` contributes at most one. The displayed
`I` attains three in both graphs. Each graph is C4-free. Neither
correction term can be discarded from (3) even when every candidate
avoids its own positive representative.

## What the construction with a large independent point side violates

In `asymmetric-exchange-barrier.md`, take `K` to be all ordinary point
vertices on full slopes. Their number is `Lq`, with `L≫r` there.
All positive-root representatives are on the same point side, so they
are independent and avoid every member of `K`. Each of the `q` positive
roots lies in `R_K` because these slopes contain every intercept. Apply
the proposed matching test using all positive roots as the representative
set. It would give `Lq<=|Z_K|<=(r−1)q`, which fails. This identifies the
specific global maximum-set restriction absent from that construction.
Small-exchange stability, the checked range of expansion inequalities,
and the numerical support-stratum bound all coexist with this failure.

## A limitation of the conflict-graph approach

Suppose every chosen vertex `q` has exactly one positive root `v(q)` and
avoids `p_{v(q)}`. Put a conflict edge between distinct `q,r` if
they are adjacent in `G`, one is adjacent to the other's selected
representative, or their selected representatives are adjacent. Every
independent set in this conflict graph satisfies (1) with `L=R_K` and
is matchable into its zero support alone. Representatives shared by
several candidates occur only once in the exchange.

There is no C4-free edge bound for the conflict graph, even for a globally
primary-optimal maximum `I` in a tree. Start with the path
`a–p_a–p_b–b`. At each of `a,b`, attach `g>=2` distinct vertices
`q`. Give each such `q` exactly `d>=2` fresh leaves. Let `I` consist
of the two path ends and all fresh leaves. A maximum independent set must
include every leaf: if it used the leaf's parent, replacing that parent by
its `d` leaves would improve it. If it missed a leaf while omitting its
parent, adding the leaf would improve it. What remains is a four-vertex
path with independence number two. Hence `I` is maximum.

Every ordinary candidate retains at least two leaf neighbors in every
maximum set, so cannot be private. Among the four path vertices, only the
two not chosen can witness private neighbors. Thus every maximum set has
at most two positive roots, and `I` attains two. Its chosen representatives
are `p_a,p_b`. All `2g` ordinary candidates are far and mixed. The single
representative edge `p_a p_b` gives every candidate at `a` a conflict
with every one at `b`. The conflict graph contains `K_{g,g}`, with
quadratic edge count. This obstruction applies to the proposed auxiliary
graph's edge estimate. Formulae (1)–(3) continue to hold.

## A bound depending only on the number of zero-support roots

Now assume `G` is C4-free. Fix an integer `d>=1`. Let `B` be any
family of outside vertices with exactly `d` neighbors in `Z`.
Their number of neighbors in `J` is unrestricted. Then

`|B| <= (d+1) max{64 j², (8z)^(2d/(d+1))}`.                     (4)

Only maximum cardinality of `I` is required here. More generally the same
bound applies to any partition `I=J⊔Z` of a maximum independent set.
In particular (4) uses neither private optimality nor a sparsity assumption
on the conflict graph described in the previous section.

On `B`, keep only actual edges of `G[B]` whose two endpoints share a zero
root. For a fixed member `q` and a particular zero root `u∈S(q)`, at
most one other member adjacent to `q` can have the same root `u`.
Two such vertices would be distinct common neighbors of `q` and `u`.
The degree in this restricted graph is therefore at most `d`. Greedy
coloring gives a class `W` of size `w>=|B|/(d+1)`. In the original
graph `G[W]`, every edge joins vertices with disjoint zero supports.

Sample the roots of `Z` independently with probability `t∈[0,1]`,
forming `T`. A member of `W` is eligible when its entire zero support
lies in `T`. Let `W_T` be the eligible family and let `e_T` be the number
of actual edges of `G[W_T]`. Deleting an endpoint of each such edge gives
an independent `K_T⊆W_T` of size at least `|W_T|−e_T`.
In the comparison with `I`, **remove all `j` positive roots** and all
of `T`. The old roots retained are precisely `Z\T`. They can be joined
to `K_T`, because the eligible vertices avoid them. The resulting
independent set has cardinality at most `a`. Thus

`|W_T|−e_T <= j+|T|`.

Each vertex is eligible with probability `t^d`. Both endpoints of a
fixed edge of `G[W]` are eligible with probability `t^(2d)`, since their
zero supports are disjoint. Taking expectations yields the exact polynomial
inequality, with `e=e(G[W])`,

`w t^d − e t^(2d) <= j+z t`.                                   (5)

For `w=0` the result is immediate. Otherwise C4-freeness of the actual
induced graph on `W` gives `e<=w^(3/2)` by the checked edge bound in
`C4EdgeBound.lean`. Set `t=(2 sqrt(w))^(-1/d)`. The vertex contribution
is `sqrt(w)/2`, and the edge contribution is at most `sqrt(w)/4`.
Therefore `sqrt(w)/4<=j+zt`.

If `sqrt(w)<=8j`, then `w<=64j²`. Otherwise `sqrt(w)/8<=zt`, whence

`w^((d+1)/(2d)) <= 8z / 2^(1/d) <= 8z`.

Raising this to `2d/(d+1)` and using `|B|<=(d+1)w` proves (4).
This is a two-color version of the uniform-support exchange argument with
the full positive side charged as an additive term. For an exactly-one-
positive class, the exponent in the second term uses `d` in place of
total support size `d+1`.

### A quantitative consequence in the hard regime

For a fixed integer `D>=1`, summing (4) gives
`O_D(j²+z^(2D/(D+1))+1)` for all outside vertices with between one and
`D` zero neighbors. Consequently, if the hard-case lower bound is of
order `j a^(p−1)`, then these fixed zero-support classes contribute a
vanishing fraction in the simultaneous regime

`j=o(a^(p−1))` and `a^(2D/(D+1)−(p−1))=o(j)`.

For example, take `p=7/4`, `D=2`, and `j` of order `a^(2/3)`.
The combined count for one or two zero neighbors is `O(a^(4/3))`,
whereas (H1) in `expansion-exchanges.md` requires order
`a^(17/12)` high mixed vertices. Thus the high mixed vertices with at least
three zero neighbors must carry almost all of that lower-bound scale.
The global target needs a bound allowing `D` to grow, or a reason that
enough mass lies in bounded zero-support classes. The exponent in (4)
approaches two as `d` grows.

## Exact finite checks

Run `python3 global_mixed_hall_check.py` in this research directory.
`global_mixed_hall_receipt.json` records the exact invocation, interpreter,
source hash, timestamps, raw stdout, stderr, and exit status.
The checker uses only the Python standard library and the existing
`skeptic_exhaustive.py` enumeration, whose SHA-256 appears in its output.

The run included all 8,597 labeled C4-free graphs of orders one through
six, plus the two seven-vertex correction-term examples. It enumerated
all 23,328 maximum independent sets in those inputs. For every nonempty
independent mixed family, each private selector, and every admissible
`L`, it searched directly for an injective support matching and checked
(2) with deterministic integer weights. This gave 28,637 matching checks.
It also tested the integer form of (4) on all 22,249 nonempty uniform
zero-support classes and verified (5) at four exact rational probabilities
per class, for 88,996 polynomial checks. The general proofs above are
hand arguments. There is no Lean acceptance receipt for these statements.

