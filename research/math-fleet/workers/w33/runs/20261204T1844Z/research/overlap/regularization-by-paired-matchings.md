# Exact regularization with twice the degree-width dimension cost

## Theorem

Let `n≥1` and let `G ⊆ Q_n` be square-free, with minimum degree `δ` and maximum degree
`Δ`. Put `k=Δ−δ`. There is a square-free, `Δ`-regular spanning subgraph
`F ⊆ Q_(n+2k)` such that every horizontal `Q_n` layer restricts to `G`.
In particular,

\[
\rho(F)=\frac{\Delta}{n+2(\Delta-\delta)}.
\tag{1}
\]

The construction and proof below are explicit and do not use a graph
factorization theorem. This is an ordinary mathematical proof; it has not
yet been verified in Lean. No novelty or priority claim is made.

## Two complementary square-free matching systems

Label the coordinates of `Q_(2k)` by `(j,b)` with `0≤j<k` and `b∈{0,1}`.
For a vertex `y`, let `P_j(y)` be the parity of all coordinates outside
the pair `(j,0),(j,1)`. For `c∈{0,1}`, define the matching `M_j^c` by
joining `y` to the vertex obtained by flipping coordinate

\[
(j,\ P_j(y)\mathbin{\oplus}c).
\]

Flipping a coordinate in pair `j` leaves `P_j` unchanged, so this rule is
an involution without fixed points. Thus `M_j^c` is a perfect matching.
For fixed `j`, the two colors choose different coordinates at every vertex;
over all `j`, the two color unions partition the cube edge set.

For each color `c` and integer `0≤t≤k`, put
`K_c^t=⋃_(j<t) M_j^c`. It is `t`-regular and square-free:

* A square using both coordinates of a single pair has only one of those
  directions selected by a fixed color.
* If its directions belong to different pairs `j` and `h`, flipping the
  direction in pair `h` toggles `P_j`. Consequently the two parallel
  edges in the direction from pair `j` cannot both belong to the color.

Also `K_0^s` and `K_1^t` are edge-disjoint for every `s,t≤k`.

## Construction of the regular graph

Use vertices `(x,y)∈Q_n×Q_(2k)`. Keep all horizontal copies of `G`.
Above each fixed base vertex `x`, put the vertical graph

\[
K_{p(x)}^{\Delta-d_G(x)},
\]

where `p(x)` is the parity of `x`. Its parameter lies in `[0,k]` by the
definitions of minimum and maximum degree. Every vertex `(x,y)` has degree

\[
d_G(x)+(\Delta-d_G(x))=\Delta.
\]

A square using two horizontal directions lies in a copy of `G`. A square
using two vertical directions lies in a `K_c^t`. In a mixed square, a
retained horizontal edge joins base vertices of opposite parity, so the
two vertical edges would have to lie in opposite color systems. Those
systems are disjoint. Thus no mixed square can be full either.

This proves square-freeness, regularity, and (1). If `k=0`, the vertical
cube has one vertex and the construction simply returns `G`.

## Consequences and precise limits

Equation (1) gives the exact identity

\[
\rho(F)-\frac12
 =\frac{\delta-n/2}{n+2(\Delta-\delta)}.
\tag{2}
\]

Therefore the following two asymptotic statements are equivalent:

1. Every square-free regular cube graph has density at most `1/2+o(1)`.
2. Every square-free `G⊆Q_n` has minimum degree at most `(1/2+o(1))n`.

One direction is immediate. For the other, a sequence with
`δ≥(1/2+ε)n` regularizes in dimension `N=n+2(Δ−δ)≤2n`, with
`ρ(F)≥1/2+ε/2`, contradicting the regular statement. The dimensions still
tend to infinity since `N≥n`.

For a uniformly near-regular sequence with `Δ−δ=o(n)`, the dimension cost
is `o(n)`, so regularization preserves the limiting density. Thus resolving
the regular case would also resolve the case with sublinear degree width.

This construction does **not** reduce arbitrary average-density extremizers
to regular graphs without loss. Its output exceeds half density exactly
when the input minimum degree exceeds `n/2`; a high average alone does not
ensure that condition. No global-extremizer near-regularity theorem is
asserted here.
