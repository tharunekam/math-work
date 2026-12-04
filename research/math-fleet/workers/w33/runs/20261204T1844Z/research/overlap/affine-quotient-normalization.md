# Affine quotients and a below-half minimum-variance star normal form

## General lifting construction

Let `m≥1`, `q=2^m`, let `V=F_2^m`, and label the `n=q−1` cube coordinates by the
nonzero vectors `a∈V`. Define

\[
\phi:\{0,1\}^{V\setminus\{0\}}\longrightarrow V,
\qquad \phi(x)=\sum_{a\ne0}x_a a.
\]

Let `H` be a simple graph on `V`. Assume that for every affine two-plane
`P⊆V`, the graph `H[P]` contains none of the three four-cycles on its four
vertices. Ordinary four-cycles whose four vertices do not form an affine
plane are permitted. Keep the cube edge `{x,x+e_a}` exactly when
`{φ(x),φ(x)+a}` is an edge of `H`.

Every coordinate square with distinct directions `a,b` maps injectively to
the affine plane `{v,v+a,v+b,v+a+b}`, and its cycle is one of the forbidden
cycles. Hence the lifted graph `G` is square-free. Since `φ` is surjective
and has uniform fibers of size `2^n/q`,

\[
e(G)=\frac{2^n}{q}e(H),\qquad
\rho(G)=\frac{2e(H)}{q(q-1)},
\]

and the degree distribution of `G` is exactly the degree distribution of
`H`, with every multiplicity multiplied by `2^n/q`.

## Exact local-normalization interface

At a vertex type `v`, identify the cube directions with `y∈V\{v}` via
`a=y+v`. Define a conflict graph `L_v` on these `q−1` labels by

\[
yz\in E(L_v)
\iff \{y,v+y+z\},\{z,v+y+z\}\in E(H).
\]

An arbitrary incident-edge replacement at a lifted vertex is square-free
if and only if its selected labels form an independent set of `L_v`.
The current independent set is `I_v=N_H(v)`. For a selected set of the
same cardinality, the change in global squared degree is exactly the
change in the weight sum with

\[
w_y=2\bigl(d_H(y)-[y\in I_v]\bigr)+1.
\]

Thus if `I_v` is a maximum independent set of `L_v` and has minimum weight
among all such sets, for every `v`, the full cube lift has maximum edge
count and minimum squared degree under every single-star replacement.
This is a local statement; it does not imply global extremality.

Distinct vertices of a fiber differ in at least three cube coordinates:
one or two distinct nonzero coordinate labels cannot sum to zero. Therefore
simultaneous star replacements at one entire fiber also have disjoint
affected square constraints and disjoint off-center neighbor sets.

## Exact checked example

`affine-q64-minvar-positive-D.json` gives 64 adjacency masks for `H`.
The independent checker

```text
python3 w33-research/overlap/verify_affine_quotient_witness.py
```

checks all 10,416 affine planes and all 31,248 corresponding four-cycles.
It checks the complete maximum-independent-set/minimum-weight condition
at each of the 64 vertex types by a separate exact include/exclude proof
search. Its 12,548 branches are either explored or pruned using checked
clique covers and integer weight lower bounds. It imports no discovery code
and trusts no optimization solver.

The cube lift has dimension 63 and

\[
\rho(G)=\frac{251}{672}<\frac12,
\qquad
\frac{D(G)}{2^{63}}=\frac{387}{16}>0,
\qquad
\frac{D(G)}{2^{63}\cdot63^2}=\frac{43}{7056}.
\]

The quotient degree multiplicities are
`22:3, 23:30, 24:27, 25:3, 27:1` and `e(H)=753`.

This refutes unconditional exact nonpositivity of `D` for minimum-variance
star normal forms. **It is below half density and therefore is not a
counterexample to the dense normalization route.** It is one finite example,
not an asymptotic family with positive limiting normalized defect. Neither
the lift bridge nor this witness has yet been verified in Lean.

## A restriction on the quotient class

Let `m_a` count the retained quotient edges of direction `a`. Every pair
of distinct such edges is a complete parallel matching in a unique affine
two-plane. A plane can contain at most one complete matching: two would
form a forbidden four-cycle. Hence

\[
\sum_{a\ne0}\binom{m_a}{2}
 \le \frac{q(q-1)(q-2)}{24}.
\]

Writing `ρ=2e(H)/(q(q−1))` and applying Cauchy–Schwarz gives

\[
q\rho^2-2\rho\le\frac{q-2}{3},
\quad
\rho\le\frac1q+\frac{\sqrt{(q-1)^2+2}}{\sqrt3\,q}.
\]

This tends to `1/√3`; it is specific to the affine quotient class. The
simpler plane edge count gives `ρ≤2/3` when `m≥2`. The quadratic bound also
holds for `q=2`, where it permits density one. Neither bound is asserted for
arbitrary cube subgraphs by this argument.

The remaining unrestricted goal is a bound `D=o(2^n n²)` for a suitable
dense global-extremizer normalization. No proof or counterexample to that
claim is supplied here.
