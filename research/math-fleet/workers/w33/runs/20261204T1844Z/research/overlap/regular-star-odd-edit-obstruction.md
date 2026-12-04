# Regular star optima can remain far from every odd-face graph

For every even `n=2k>=4`, there is an explicit `(k+1)`-regular
square-free graph `G_n` in `Q_n` with the following properties:

\[
\rho(G_n)=\frac12+\frac1n,\qquad
\frac{D(G_n)}{2^n}=-\frac{n-4}{8}.
\]

Every single-star replacement loses edges or, at equal edge count,
increases degree energy unless it is the unchanged star. Regularity also
makes `G_n` a global degree-energy minimizer among **all graphs at its
edge count**. Nevertheless, its distance to every odd-face graph is at
least `(n-sqrt(n)-2)2^n/4`, and its signed operator norm is at least `n-2`.

This is an ordinary proof with independent finite checks, not a Lean
certificate or a novelty claim. It strengthens the preceding local
normalization obstruction by imposing regularity. It gives no global
edge-optimality assertion, no fixed positive asymptotic density excess,
and no obstruction to `D=o(2^n n^2)`.

## 1. A regular flat starting graph

Partition coordinates into pairs `(j,0),(j,1)`, `0<=j<k`. Write
`p_j=x_(j,0)+x_(j,1)` in `F_2`, and `P_j=sum_(l!=j) p_l`.
In pair `j` retain exactly the direction with label `b=P_j`.
Flipping either bit in pair `j` leaves `P_j` unchanged, so this is an
undirected `k`-regular graph `F_n`.

A face within one pair has two opposite retained edges. On a face using
two different pairs, flipping either direction reverses the selected
label in the other pair, so there is exactly one retained edge in each
direction. Those two edges are adjacent. Thus every face has exactly two
retained edges, `F_n` is square-free, and its density is one half.

At a vertex, write `I` for its one selected direction in each pair and
`M` for the other direction in each pair. The conflict graph of `F_n`
is a clique on `M` together with the isolated vertices `I`: between
different pairs both away edges are retained exactly when both current
directions are omitted; within one pair there is no conflict.
Its maximum independent-set size is `k+1`.

## 2. A missing perfect matching using just the first two pairs

Call the first two pairs `a=(a0,a1)` and `b=(b0,b1)`, with parities
`p=a0+a1` and `q=b0+b1`. Fix all remaining coordinates, and let `e`
be their total bit parity. All expressions in this section are in `F_2`.
The omitted direction in pair `a` has label `1+q+e`, and the omitted
direction in pair `b` has label `1+p+e`.

Define

\[
h=a0+b0+pq+e(p+q).
\]

Choose the omitted `a` edge when `h=0`, and the omitted `b` edge when
`h=1`. This defines a perfect matching `L_n` disjoint from `F_n`.
Indeed, along an omitted `a` edge the change in `a0` is `q+e`, while
the change in `pq+e(p+q)` is also `q+e`; their sum is zero. Thus `h`
is unchanged at the other endpoint. The analogous calculation applies
to the omitted `b` edge. Every vertex chooses exactly one edge, and
both endpoints make the same choice.

No face contains two edges of `L_n`. For a face using two different
pairs, its two omitted edges in `F_n` are adjacent, and a matching
cannot contain both. Within pair `a` or `b`, the two omitted edges are
opposite. Passing between them along the other coordinate changes `h`
by one: in pair `a` that coordinate has label `q+e`, so the change is
`(1+q+e)+(q+e)=1`; the calculation in pair `b` is identical. Thus only
one of those two opposite edges is selected by `L_n`. A face within any
other pair contains no edge of `L_n`.

Set `G_n=F_n union L_n`. Every face consequently has two or three
retained edges, so `G_n` is square-free and `(k+1)`-regular.

## 3. Both star conditions, and fixed-count global energy minimality

Adding edges can only add conflicts to a star link. The old link has
independence number `k+1`, while the new current star is legal and has
size `k+1`. Hence the new link also has independence number `k+1`.
No star replacement increases the edge count.

In a `d`-regular graph, an equal-size replacement removing `t` incident
edges and adding `t` different ones leaves the center's degree fixed.
Its distinct removed and added neighbors change from `d` to `d-1` and
`d+1`. The energy change is therefore

\[
t((d-1)^2+(d+1)^2-2d^2)=2t.
\]

It is strictly positive for every changed equal-size star. At the
global level, Cauchy gives `sum d(v)^2 >= (sum d(v))^2/2^n`, with
equality for a regular graph. Thus `G_n` minimizes degree energy among
all graphs with its number of edges; only global **edge-count**
extremality is missing.

## 4. Counts, defect, edit distance, and signed norm

The perfect matching adds `2^(n-1)` edges to the half-density graph.
Thus `e(G_n)=(n+2)2^(n-2)` and the stated density follows. Each matching
edge lies in `n-1` faces, with no face containing two matching edges.
Hence there are `(n-1)2^(n-1)` three-edge faces. The remaining opposite
pairs are exactly the faces within the `k-2` untouched coordinate pairs:

\[
a_{2o}=(k-2)2^{n-2},\qquad a_0=0,
\qquad D=-\frac{(n-4)2^n}{8}.
\]

Every face of `F_n` is even. The symmetric-difference argument in
`half-density-odd-edit-obstruction.md` gives distance at least
`(n-sqrt(n))2^n/4` from `F_n` to every odd-face graph. Since
`|L_n|=2^(n-1)`, the triangle inequality gives

\[
\operatorname{dist}(G_n,\text{odd-face})
 \ge\frac{(n-\sqrt n-2)2^n}{4}.
\]

After division by the ambient edge count, the lower bound tends to
one half. A negative finite lower bound is simply uninformative.

For completeness, the starting graph is a gauge of the unsigned cube.
For signs positive on retained edges, put

\[
\tau(x)=(-1)^{\sum_jx_{j,1}+\sum_{j<l}p_jp_l}.
\]

Flipping direction `(j,b)` changes its exponent by `b+P_j`, exactly the
edge sign exponent of `F_n`. Its signed matrix therefore has norm `n`.
Adding the matching changes this matrix by twice the matching adjacency
matrix, whose norm is one. The reverse triangle inequality gives
`||S_(G_n)||>=n-2`. Meanwhile regularity gives `S_(G_n)1=2*1`, a much
smaller action on the constant vector.

## Finite verification and limits

The independent standard-library checker constructs `F_n`, the explicit
matching, and `G_n` for `n=4,6,8`; verifies every face and every matching
endpoint; checks the old and new link relations; and enumerates all star
choices at every vertex to verify their maximum cardinalities. The
regular-degree energy change follows by the displayed identity.

The family approaches density one half from above. It therefore supplies
a rigorous obstruction to an odd-face approximation inferred solely from
regularity, fixed-count energy minimization, and the local star conditions.
It does not settle the unrestricted density conjecture or contradict an
extremizer-specific argument.
