# Half-density and star-normal graphs can stay far from every odd-face graph

## Scope

This is an explicit family and an ordinary proof, independently reviewed
within this research run. The starting alternating-layer observation and
the edit-distance argument were supplied by the root worker; the filled
direction and star-normalization calculations are the parallel worker's
continuation. No novelty or Lean certification is claimed.

For every `n>=2` there is a square-free cube graph `H_n` of density exactly
`1/2`, with `D=0`, whose distance from every odd-face graph is at least

\[
\frac{(n-\sqrt n)2^n}{4}.
\tag{1}
\]

There is also a square-free graph `J_n` of density `1/2+1/(2n)` that
satisfies both the maximum-edge and minimum-energy conditions for every
single-star replacement. It still has `D=0` and is at distance at least

\[
\frac{(n-\sqrt n-1)2^n}{4}
\tag{2}
\]

from every odd-face graph. Its signed adjacency operator has norm
`sqrt((n-1)^2+1)`, which is of order `n` despite its zero scalar defect.

These are obstructions to blanket small-edit odd-face normalizations,
including ones that assume the two local star conditions or merely a
strictly positive, dimension-dependent excess over density `1/2`.
They do not refute a normalization restricted to global edge extremizers
or graphs with density at least `1/2+epsilon` for a fixed positive
`epsilon`. They do not refute a bound `D=o(2^n n^2)`: their defect is zero.

## Alternating weight layers

Write cube vertices as bit vectors and let `|x|` denote Hamming weight.
Retain an edge in `H_n` exactly when its lower-weight endpoint has even
weight. In a coordinate square the two lower edges have lower weight
`k`, and the two upper edges have lower weight `k+1`. Exactly one of
these pairs is retained. Therefore every face has exactly two adjacent
retained edges, and `H_n` is square-free.

In each direction, the lower endpoint has its direction bit zero and
arbitrary other `n-1` bits. Since `n>=2`, exactly half those other-bit
vectors have even weight. Hence

\[
e(H_n)=n2^{n-2},\qquad \rho(H_n)=1/2.
\]

No face is empty or has two opposite retained edges, so `D=0`.

## Distance to odd-face graphs

Let `K` be any odd-face graph on the same cube. A face has an even number
of edges in `H_n` and an odd number in `K`, so it has an odd number in
their symmetric difference `H_n triangle K`. The symmetric difference
is itself an odd-face graph.

For an odd-face graph `L`, the signed-cube identity `S^2=nI` gives the
standard upper bound

\[
e(L)\le\frac{(n+\sqrt n)2^n}{4}.
\]

Its edge complement is also odd-face, since every face has four edges.
Applying the same upper bound to the complement gives

\[
e(L)\ge\frac{(n-\sqrt n)2^n}{4}.
\]

Use `L=H_n triangle K` to obtain (1). Relative to the ambient cube's
`n2^(n-1)` edges, this distance is at least

\[
\frac12-\frac1{2\sqrt n}.
\]

Thus a vanishing fraction of edits cannot turn all density-one-half
square-free graphs into odd-face graphs. The argument in fact applies to
any starting graph whose every face has even edge parity; the explicit
`H_n` supplies the square-free half-density instance.

## Fill one coordinate direction

Fix a distinguished direction `0`, and form `J_n` by adding to `H_n`
every omitted edge in that direction. These added edges form a matching
of size `2^(n-2)`. A face not involving direction `0` remains a two-edge
adjacent face. A face involving `0` originally has exactly one retained
edge in direction `0`, and becomes a three-edge face after the other is
added. Therefore `J_n` is square-free and

\[
e(J_n)=(n+1)2^{n-2},\qquad
\rho(J_n)=\frac12+\frac1{2n}.
\]

There are `(n-1)2^(n-2)` three-edge faces and
`binom(n-1,2)2^(n-2)` two-edge adjacent faces. Again `D=0`.
The triangle inequality for symmetric difference gives

\[
|E(J_n)\triangle E(K)|
 \ge |E(H_n)\triangle E(K)|-|E(J_n)\triangle E(H_n)|,
\]

which proves (2). The relative lower bound is
`1/2-1/(2sqrt(n))-1/(2n)`, tending to one half. When the finite displayed
bound is negative it is simply uninformative; no negative distance is
asserted.

## Every root satisfies both star conditions

At a root `v`, let `I` be its retained horizontal directions and `M`
its omitted horizontal directions. Direction `0` is always retained, so
the current incident direction set is `I union {0}`.

The conflict graph on directions has an edge `ij` exactly when both
opposite edges of the `ij` square, away from `v`, are retained.
For two horizontal directions, the two-adjacent-edge rule gives a
conflict exactly when both directions belong to `M`. For a pair `0,j`,
the two vertical edges are retained and the two horizontal edges have
opposite retention values; its away pair is retained exactly when
`j in M`. Consequently the conflict graph is

\[
K_{\{0\}\cup M}\ \text{ together with the isolated vertices }I.
\tag{3}
\]

A legal star replacement chooses an independent set of this graph. Every
maximum independent set has the form `I union {c}` for some
`c in {0} union M`. In particular, no star replacement increases the
edge count.

Put `s=|I|`. Flipping direction `0` complements all horizontal retention
bits, so

\[
d(v^0)=1+|M|=n-s.
\]

If `j in M`, flipping `j` leaves that missing edge missing and reverses
every other horizontal retention bit. Hence

\[
d(v^j)=1+(|M|-1)=n-1-s=d(v^0)-1.
\tag{4}
\]

The only changed maximum-cardinality star choices replace direction
`0` by one `j in M`. The exact degree-energy change is

\[
2\bigl(d(v^j)-d(v^0)+1\bigr)=0.
\]

Thus every legal equal-size replacement has the same energy as the
current star. The graph satisfies the minimum-energy condition among
maximum-cardinality replacements at every vertex. This is a local
statement; no global edge optimality or global minimum energy is asserted.

## Zero scalar defect does not bound the signed operator norm

Use sign `+1` for retained edges and `-1` for omitted edges. Let `B_r`
be the ordinary adjacency matrix of `Q_r`, where `r=n-1`. For the
alternating-layer graph in dimension `r`, define

\[
\tau(z)=(-1)^{\binom{|z|}{2}}.
\]

Across an edge from weight `k` to `k+1`, the product of endpoint gauges
is `(-1)^k`, exactly its alternating-layer sign. Therefore its signed
matrix is `S=diag(tau) B_r diag(tau)` and `||S||=r`.

The two facets of `J_n` perpendicular to direction `0` have opposite
horizontal signs, while every vertical sign is positive. Its full signed
matrix is therefore

\[
T=\begin{pmatrix}S&I\\I&-S\end{pmatrix},\qquad
T^2=\begin{pmatrix}S^2+I&0\\0&S^2+I\end{pmatrix}.
\]

Hence

\[
\|T\|=\sqrt{(n-1)^2+1}.
\]

At every vertex the number of incident even faces is exactly
`E_v=binom(n-1,2)`: these are precisely the faces not using direction
`0`. Therefore the general even-face row-sum estimate is attained:

\[
n+2\max_v E_v=n+2\binom{n-1}2=(n-1)^2+1=\|T\|^2.
\]

By contrast, the constant vector satisfies `||T1||^2=n*2^n`. One can
see this directly from `D=0` and the square-defect identity, or from the
mean degree `(n+1)/2` and degree variance `(n-1)/4`. Thus the constant-
vector norm is only `sqrt(n)*||1||`, while the full operator norm has
order `n`.

This gives an explicit failure of any implication from `D=0` plus the
two single-star conditions to an `o(n)` signed operator norm. It also
explains why controlling the constant-vector defect cannot be substituted
for the rank/operator estimates used in the geodesic route.

## Independent finite checks

`verify_half_density_odd_edit_obstruction.py` constructs these graphs for
`2<=n<=8`, checks every face and both density formulas, and enumerates
every star direction set at every vertex of `J_n`. It checks (3) directly
against the graph, the maximum independent-set sizes, and equality of
the energy weights for all maximizing choices. The checker also verifies
the explicit horizontal gauge and the two-facet sign rule.

The asymptotic edit lower bound itself follows from the ordinary argument
above and the odd-face density theorem; the finite checker does not
enumerate all target odd-face graphs or certify the unrestricted root.
