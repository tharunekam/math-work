# Exact simultaneous parity-complement exchanges

This is a finite ordinary proof and an independently enumerated Boolean
criterion. It gives necessary inequalities for a globally edge-extremal
square-free cube graph. It does **not** prove the proposed
`D = O(2^n n^(3/2))` bound, and it does not infer global optimality from
single-star optimality. No novelty claim is made.

## 1. Setup and the simultaneous operation

Let `H` be a graph contained in `Q_n` with no coordinate square, and let
`U,W` be the two cube parity classes. Write `d(v)=deg_H(v)` and

\[
h_v=2d(v)-n.
\]

For `X subset U`, complement **every** edge incident with each center
`v in X`, relative to its `n` cube edges. The incident edge sets of
different centers in `U` are disjoint, so this operation is well defined.
Denote the resulting graph by `H^X`. Disjoint edge supports do not by
themselves guarantee that `H^X` is square-free.

Every coordinate face has two opposite corners `a,b in U` and two
opposite corners `u,w in W`. Let

\[
A=(1_H(au),1_H(aw)),\qquad
B=(1_H(bu),1_H(bw)),
\]

and let `x=1_X(a)`, `y=1_X(b)`. The operation replaces a selected row by
its bitwise complement. A face becomes full exactly when both resulting
rows are `(1,1)`.

## 2. Complete local truth table

Assume the old face is not full. The following list is exhaustive.

| Old face pattern | Necessary and sufficient condition |
| --- | --- |
| Empty: `A=B=(0,0)` | Not both `x` and `y` |
| Two adjacent edges centered at `a`: `A=(1,1), B=(0,0)` | `y` implies `x` |
| Two adjacent edges centered at `b`: `A=(0,0), B=(1,1)` | `x` implies `y` |
| Every other old pattern | No condition |

For the last row, at least one of `A,B` has one zero and one one. A
mixed row stays mixed after complementation, so the face cannot become
full. In the first three rows both old rows are constant and the stated
condition follows by complementing their bits.

In particular, a two-edge face centered at an **odd** corner imposes no
restriction when the even stars are complemented; its two even rows are
both mixed. The same is true of a two-edge opposite pair and of every
one-edge or three-edge face.

## 3. The exact global closure and incompatibility criterion

Construct a directed graph `R_U` on `U`. Every two-edge face centered at
`a in U`, with opposite even corner `b`, contributes the arc `b -> a`.
Construct an undirected graph `Z_U` on `U`. Every empty coordinate face
contributes its pair of opposite even corners as an edge.

Then

\[
\boxed{\ H^X\text{ is square-free}
\iff X\text{ is forward closed in }R_U
\text{ and independent in }Z_U.\ }
\]

Here forward closed means that `b in X` and an arc `b -> a` imply
`a in X`. Independence means that `X` does not contain both endpoints
of any edge of `Z_U`. This is an exact two-variable Boolean constraint
system: implications from adjacent two-edge faces, and negative clauses
from empty faces. All faces are checked in the displayed table, so there
is no additional interaction condition to impose for this particular
simultaneous operation.

A directed strongly connected component must be selected all at once.
Its forward closure is unselectable if that closure contains both
endpoints of an empty-face edge. Thus the collection of legal flip sets
can be much smaller than the collection of arbitrary sets of low-degree
vertices. This obstruction cannot be omitted in an averaging argument.

## 4. Exact edge-count and degree-energy changes

Because every changed edge has exactly one endpoint in `U`,

\[
G_X:=e(H^X)-e(H)
=\sum_{v\in X}(n-2d(v))
=-\sum_{v\in X}h_v.
\tag{1}
\]

For `u in W`, define

\[
\Delta_u=\sum_{v\in X:\,v\sim_{Q_n}u}
             (1-2\,1_H(vu)).
\]

Then `d_(H^X)(u)=d_H(u)+Delta_u` and
`sum_(u in W) Delta_u=G_X`. The degree at a selected center changes from
`d(v)` to `n-d(v)`, so its centered degree changes from `h_v` to `-h_v`.
Consequently the centered square sum changes only on `W`:

\[
\sum_v h_v(H^X)^2-\sum_vh_v(H)^2
=4\sum_{u\in W}(h_u\Delta_u+\Delta_u^2).
\tag{2}
\]

For the ordinary degree energy `E(H)=sum_v d(v)^2`, the equivalent exact
identity is

\[
\boxed{\ E(H^X)-E(H)
=2nG_X+\sum_{u\in W}(h_u\Delta_u+\Delta_u^2).\ }
\tag{3}
\]

One can also derive (3) directly: the selected centers contribute
`n G_X`; the opposite vertices contribute
`sum_u(2d(u) Delta_u+Delta_u^2)`, and `2d(u)=n+h_u`.

If `H` has the maximum possible number of edges among square-free
subgraphs of `Q_n`, then **every** legal set `X` from Section 3 satisfies

\[
\boxed{\ \sum_{v\in X}h_v\ge0.\ }
\tag{4}
\]

If, in addition, `H` has minimum degree energy among graphs with that
maximum edge count, then every legal `X` satisfying `sum_(v in X)h_v=0`
satisfies

\[
\boxed{\ \sum_{u\in W}h_u\Delta_u
          +\sum_{u\in W}\Delta_u^2\ge0.\ }
\tag{5}
\]

Both claims hold with the two parity classes reversed. Equation (4)
uses global edge extremality, and (5) uses the additional global energy
minimum. A single-star local optimum does not justify either condition
for an arbitrary multi-center legal set.

## 5. Flips in both parity classes have extra interference

For a vertex sign `eta(v) in {+1,-1}`, the full gauge operation changes
the retained-edge sign `sigma(vu)=2*1_H(vu)-1` to

\[
\sigma'(vu)=\eta(v)\sigma(vu)\eta(u).
\]

The product of the four edge signs of a face is invariant. Thus a face
with an odd number of retained edges can never become full under any
gauge. On a face with even parity, there are exactly two of the sixteen
vertex-sign assignments that make all four new edge signs positive;
the two assignments differ by reversing all four vertex signs.
Equivalently, choose face vertex signs `tau` satisfying
`sigma(vu)=tau(v) tau(u)` on its four edges, which is possible precisely
because the face parity is even. The prohibited choices are exactly
those for which `eta(v) tau(v)` is constant on the four corners.

It is therefore invalid to choose a flip set in `U` and a flip set in
`W` independently using the two constraint systems of the **original**
graph and assume that their combined operation is legal. For example,
start with the two horizontal edges of `Q_2`. Flipping either of the
two top corners alone leaves a square-free two-edge graph. Flipping
both top corners makes the entire square full. The two top corners
belong to different parity classes.

One may apply the one-parity criterion sequentially, but the constraint
system for the second operation must be recomputed after the first.

## 6. Relation to the requested defect estimate

For a square-free graph, let `D=a_0-a_(2o)` be empty faces minus faces
with exactly two opposite retained edges. The exact count identity is

\[
D=\frac18\left(\sum_vh_v^2-2^n n\right).
\tag{6}
\]

If the mean degree is at least `n/2`, then `sum_vh_v>=0`. A sufficient
one-sided estimate for the proposed scale would be

\[
\sum_v(h_v)_+\le C2^n\sqrt n.
\tag{7}
\]

Indeed `sum |h|<=2 sum h_+`, and `|h_v|<=n`, so (6) would give

\[
D\le\frac C4\,2^n n^{3/2}-\frac18\,2^n n.
\]

Equations (4) and (5) are valid necessary global exchange inequalities.
No implication from them to (7) has been proved here. In particular,
the closure and empty-face conditions in Section 3 must be respected:
one cannot substitute all negative-degree centers into (4) without
first proving that their set, or a controlled enlargement, is legal.

There is a second, stronger limitation. If every vertex already has
degree at least `n/2`, then every `h_v` is nonnegative and (4) holds for
every set, even without any square constraints. In a hypothetical
`d`-regular counterexample with `d>(1/2+epsilon)n`, every nonempty
one-parity complement strictly loses edges. Its equal-edge-count
condition (5) is then vacuous. Consequently these whole-star complement
inequalities alone cannot exclude regular dense counterexamples or
prove (7). A successful extension needs genuinely different exchanges
or an additional global constraint.

## Verification scope

`check_star_parity_complement.py` independently enumerates all local
face patterns and all parity flips, all full gauges on square-free face
patterns, and every square-free graph in `Q_3` with every one-parity
flip set. It checks the closure criterion against direct edge tests and
checks (1)--(3) by direct degree counts. It also checks (4)--(5) on the
finite globally extremal, minimum-energy graphs discovered by complete
enumeration in `Q_3`. This is a finite cross-check of the ordinary proof,
not a Lean certificate or an asymptotic result.
