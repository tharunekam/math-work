# Affine quotient cube graphs have vanishing asymptotic density

## Status and scope

This is an ordinary mathematical reduction to the published density
Hales--Jewett theorem. The reduction was independently reviewed in this
research run. It is not a Lean formalization, and no novelty claim is made.
It rules out a proposed class of asymptotic counterexamples; it does not
establish the unrestricted Erdős 86 theorem.

Let `m>=1`, `q=2^m`, and let `H` be a simple undirected graph on
`V=F_2^m`. Assume that no affine two-dimensional plane in `V` contains
four edges of `H` forming a cycle. This means avoiding all three possible
four-cycles on each affine plane, not merely one selected orientation.

Then, uniformly over all such graphs,

\[
\frac{2e(H)}{q^2}\longrightarrow 0 \qquad(m\longrightarrow\infty).
\tag{1}
\]

Consequently the full-generator quotient lift to `Q_(q-1)` satisfies

\[
\rho(G_H)=\frac{2e(H)}{q(q-1)}\longrightarrow0.
\tag{2}
\]

Thus this entire quotient class is asymptotically sparse. This conclusion
is stronger asymptotically than the earlier elementary finite bound tending
to `1/sqrt(3)`. It gives no useful explicit convergence rate here and does
not conflict with the finite 753-edge graph on 64 quotient vertices.

## Published input

For every alphabet size `k` and every `eta>0`, there is an integer
`DHJ(k,eta)` such that every subset of `[k]^m` with at least `eta*k^m`
elements contains a combinatorial line once `m>=DHJ(k,eta)`. A line has
a nonempty variable set of coordinates; all variable coordinates take the
same letter, which ranges over the full alphabet, while all other
coordinates remain fixed.

This is Theorem 1.4 of D. H. J. Polymath, *A new proof of the density
Hales--Jewett theorem*, Annals of Mathematics 175 (2012), 1283--1327,
DOI 10.4007/annals.2012.175.3.6. The paper attributes the original theorem
to Furstenberg and Katznelson (1991). We use the theorem with `k=4`.

Primary sources inspected:

- Published paper, definition of a line on page 1284 and Theorem 1.4 on
  page 1285:
  https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf
- Journal record:
  https://annals.math.princeton.edu/2012/175-3/p06
- Author preprint, also Theorem 1.4:
  https://arxiv.org/abs/0910.3926

## A line in the adjacency support is a forbidden affine cycle

Identify an ordered pair `(x,y)` in `V x V` with its word of coordinate
pairs

\[
((x_1,y_1),\ldots,(x_m,y_m))\in\{00,01,10,11\}^m.
\]

Let `A_H` be the set of these words for which `xy` is an edge of `H`.
Symmetry and absence of loops give

\[
|A_H|=2e(H),\qquad \operatorname{density}(A_H)=\frac{2e(H)}{4^m}.
\tag{3}
\]

Suppose a combinatorial line were contained in `A_H`. Let `T` be its
nonempty variable set and let `t` be the nonzero indicator vector of `T`.
Write `(x,y)` for its word whose variable letter is `00`; then both `x`
and `y` vanish on `T`. The four words of the line are precisely

\[
(x,y),\quad (x+t,y),\quad(x,y+t),\quad(x+t,y+t).
\tag{4}
\]

Since `(x,y)` belongs to the adjacency support, `x!=y`. The vector
`a=x+y` is therefore nonzero, and it vanishes on `T`. In particular
`a!=t`, so the nonzero vectors `a,t` are linearly independent over `F_2`.
The four vertices

\[
x,\quad y=x+a,\quad x+t,\quad y+t=x+a+t
\]

are distinct and form an affine two-plane. The four adjacency statements
in (4), with undirected symmetry used when needed, give the cycle

\[
x\;--\;y\;--\;(x+t)\;--\;(y+t)\;--\;x.
\]

This contradicts the hypothesis on `H`. Hence `A_H` is line-free.

If `c_(m,4)` is the largest size of a line-free subset of `[4]^m`, this
argument proves the exact finite inequality

\[
2e(H)\le c_{m,4}.
\tag{5}
\]

Density Hales--Jewett states that `c_(m,4)/4^m -> 0`, which proves (1).
For example, for every `epsilon>0`, all
`m>=max(1,DHJ(4,epsilon/2))` satisfy `rho(G_H)<epsilon`: otherwise (3)
has density at least `epsilon*(1-1/q)>=epsilon/2` and must contain a line.

## The cube lift and its density

Label the `q-1` cube directions by the nonzero vectors `a` in `V`, and
put `phi(z)=sum_a z_a*a`. Retain a cube edge when its two images under
`phi` are adjacent in `H`. The map `phi` is surjective and each fiber has
size `2^(q-1)/q`. Every quotient edge therefore has exactly this many
cube edges above it, and

\[
e(G_H)=\frac{2^{q-1}}q e(H),\qquad
\rho(G_H)=\frac{2e(H)}{q(q-1)}.
\]

Distinct nonzero direction labels give independent directions over
`F_2`, so a cube square maps injectively to an affine two-plane. Conversely
all edge directions of every affine-plane cycle occur among these labels.
Thus the assumed affine-cycle condition is exactly the condition that
this full-generator lift be square-free. Since `q/(q-1)->1`, (1) implies (2).

## Extension to a dense set of distinct quotient directions

The same obstruction holds if the directions are only a spanning set
`D` of distinct nonzero vectors of `F_2^m`, of size `n`, provided `n/q`
is bounded below by a positive constant. In this case require `H` to have
only edges whose differences belong to `D` and lift to `Q_n` using these
labels. Every affine cycle retained in `H` uses two directions in `D`,
so square-freeness of the lift again implies the hypothesis above.
Surjectivity again gives

\[
\rho(G_H)=\frac{2e(H)}{qn}
         =\frac qn\frac{2e(H)}{q^2}\longrightarrow0.
\]

Equivalently, linear quotient descriptions with distinct nonzero columns
and only `O(n)` quotient vertices cannot support a positive-density
square-free family as `n->infinity`. There is no such conclusion here
when the quotient has many more than `n` vertices. The unrestricted cube
can itself be viewed as the identity quotient with `2^n` vertices, which
falls outside this hypothesis.

## Finite verification and remaining gap

`verify_affine_dhj_reduction.py` checks the line-to-cycle geometry for
every nonempty-variable word template through dimension 7. It also
checks that the stored 64-vertex witness has no such line. These checks
do not verify or replace density Hales--Jewett; the asymptotic implication
uses the published theorem stated above.

No reduction from arbitrary cube graphs to these quotient graphs is
provided. Neither the full Erdős 86 statement nor an unrestricted
normalization to small affine quotients follows from this result.
