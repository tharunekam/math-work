# Exact defect formula for parity-layer products

## Setup and statement

For a square-free spanning subgraph `J` of a cube, put
`D(J)=a_0(J)−a_opp(J)`, counting empty coordinate squares and squares with
exactly two opposite retained edges. Allow dimension one, where both counts
are zero. Let `k,r≥1`, `N=2^k`, and `M=2^r`.

Take edge-disjoint square-free graphs `A,B ⊆ Q_k`, and a square-free graph
`K ⊆ Q_r`. Write `a=e(A)`, `b=e(B)`, `t=e(K)`, and let
`R=kN/2−a−b≥0` be the number of horizontal cube edges in neither `A` nor `B`.
Define a graph `F ⊆ Q_(k+r)` on pairs `(x,y)` by:

1. Put a copy of `A` in the horizontal layer at even-parity `y` and a copy of
   `B` at odd-parity `y`.
2. At each fixed `x`, put a copy of `K` in the vertical coordinates.

Then `F` is square-free and

\[
e(F)=\frac M2(a+b)+Nt,
\qquad
D(F)=\frac M2\bigl(D(A)+D(B)\bigr)+ND(K)
       -R\left(2t-\frac{rM}{2}\right).
\tag{1}
\]

Moreover,

\[
D(A)+D(B)\le (k-1)R.
\tag{2}
\]

Consequently, if `D(K)=0` and the average vertical degree is `r/2+q`, then

\[
D(F)\le MR\left(\frac{k-1}{2}-q\right).
\tag{3}
\]

In particular, **such a product cannot have positive defect when
`q≥(k−1)/2`**. Regularity of `K` is not needed for this conclusion.

## Proof of square-freeness

Squares whose two directions are horizontal or whose two directions are
vertical lie in one of the assumed square-free graphs. A mixed square has
one horizontal edge in an `A` layer and its parallel edge in a `B` layer,
since a vertical cube edge changes parity. The two horizontal edges cannot
both be retained because `A` and `B` are edge-disjoint. This covers all
coordinate squares.

## Proof of the exact identity

For dimension `s`, write `C_s=binom(s,2)2^(s−2)` for the number of squares
(with `C_1=0`), and `S(J)=Σ_v d_J(v)^2`. The standard square identity is

\[
S(J)=2s\,e(J)-2C_s+2D(J).
\tag{4}
\]

Each parity side of a bipartite cube subgraph has degree sum equal to its
edge count. Degrees in `F` add, so

\[
S(F)=\frac M2\bigl(S(A)+S(B)\bigr)+NS(K)+4(a+b)t.
\]

Also `C_(k+r)=MC_k+NC_r+krNM/4`. Substitute these formulas and the edge
count into (4). The result before using `R` is

\[
D(F)=\frac M2(D(A)+D(B))+ND(K)
 +\left(2t-\frac{rM}{2}\right)\left(a+b-\frac{kN}{2}\right),
\]

which is (1).

## Proof of the uncolored-edge bound

Color horizontal edges red (`A`), blue (`B`), or uncolored. For each square,
its contribution to `D(A)+D(B)` is at most its number of uncolored edges.
If there are no uncolored edges, the permitted color splits are `3+1` or
`2+2`; their contributions are zero, except that an alternating `2+2`
pattern contributes `−2`. If there is one uncolored edge, the contribution
is at most one. If there are two or three, the contribution is at most one.
If all four are uncolored, it is two. These cases prove the pointwise bound.
Every uncolored edge belongs to exactly `k−1` coordinate squares, giving
(2). Formula (3) follows from `2t=M(r/2+q)`.

## Research implication and scope

A proposed construction was to preserve a difficult horizontal partial
two-coloring while using a large, biased vertical odd-square block to make
horizontal edge exchanges costly. Inequality (3) is a rigorous obstruction
to obtaining positive defect from that construction once the vertical bias
crosses the displayed threshold. It does not rule out other products,
irregular vertical graphs with nonzero defect, or more general local traps.

The formula and its consequence are exact algebraic lemmas about this
restricted construction; they are not an upper bound for arbitrary
square-free cube subgraphs and do not prove `Erdos86.erdos_86`. No Lean
verification of this lemma is claimed in this note. Identity (4) is already
used in Zhou et al., https://arxiv.org/abs/2611.27284v2; it is not claimed as
a new identity.
