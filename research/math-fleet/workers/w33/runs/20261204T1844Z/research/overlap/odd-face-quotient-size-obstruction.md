# Odd-face signings require large vertex quotients

## Status and scope

This is a self-contained finite-dimensional linear-algebra argument,
independently reviewed in this research run. It is not a Lean certificate,
and no novelty is claimed for the standard Clifford-algebra argument.
It explains a limitation of small-quotient reductions. It gives no new
unrestricted density bound and does not normalize general square-free
graphs to odd-face graphs.

Suppose a signing of the edges of `Q_n`, with `n>=1`, has sign product
`-1` on every coordinate square and factors through a linear quotient

\[
\phi:\mathbb F_2^n\twoheadrightarrow\mathbb F_2^m.
\]

Then

\[
m\ge\lfloor n/2\rfloor.
\tag{1}
\]

In particular, the number of vertex types is at least
`2^floor(n/2)`. Odd-face models can therefore escape the small-quotient
density obstruction by requiring exponentially many types.

## Quotient matrices

Put `q=2^m` and `a_i=phi(e_i)`. Let
`epsilon_i(y) in {+1,-1}` be the sign of an edge in direction `i` above
type `y`. Undirected consistency gives

\[
\epsilon_i(y+a_i)=\epsilon_i(y).
\]

On real functions on the quotient define

\[
(S_i f)(y)=\epsilon_i(y)f(y+a_i).
\]

Each `S_i` is a real symmetric orthogonal signed permutation matrix, and
`S_i^2=I`. The odd-face condition is precisely

\[
\epsilon_i(y)\epsilon_j(y+a_i)
   =-\epsilon_j(y)\epsilon_i(y+a_j)
\qquad(i\ne j),
\]

which gives

\[
S_iS_j=-S_jS_i\qquad(i\ne j).
\tag{2}
\]

The size argument below needs only (2) and the orthogonal involution
properties; it applies to arbitrary real matrices with those properties.

## Conjugation and trace

For a subset `A` of the `n` directions, let `S_A` be the product of its
matrices in increasing order, with `S_empty=I`. Moving `S_j` past the
factors and using `S_j^2=I` gives

\[
S_jS_AS_j=(-1)^{|A|-\mathbf1_{j\in A}}S_A.
\tag{3}
\]

Conjugation does not change trace. Therefore `tr(S_A)=0` whenever a
choice of `j` makes the exponent in (3) odd.

If `A` is nonempty and has even size, choose `j in A`. If `A` has odd
size and is not the full direction set, choose `j outside A`. Hence the
trace vanishes for every nonempty subset, with the only possible
exception being the full set when `n` is odd.

For distinct subsets `A,B`, cancellation and (2) give

\[
S_A^T S_B=\pm S_{A\mathbin\triangle B}.
\tag{4}
\]

Every `S_A` is orthogonal, so its squared Frobenius norm is `q`.

If `n` is even, the possible exception in the trace calculation cannot
occur. Equations (3)--(4) show that all `2^n` matrices `S_A` are nonzero
and pairwise orthogonal for the Frobenius inner product. The vector space
of real `q x q` matrices has dimension `q^2`, so

\[
q^2\ge2^n \qquad(n\text{ even}).
\tag{5}
\]

If `n` is odd, use only subsets of the first `n-1` directions. A nonempty
symmetric difference of two such subsets is never the full set of all
`n` directions. The same proof gives

\[
q^2\ge2^{n-1}\qquad(n\text{ odd}).
\tag{6}
\]

Substituting `q=2^m` proves (1). These lower bounds are sufficient for
the complexity observation here; no claim that they are the sharp real
representation bounds in every dimension is made.

## A further elementary constraint on a linear quotient kernel

The signed permutation description also gives a useful necessary
condition on each linear relation among the coordinate labels. Suppose
`A` has `k` elements and

\[
\sum_{i\in A}a_i=0.
\]

The unsigned permutation underlying `S_A` is translation by this sum,
so it is the identity. Thus `S_A` is a diagonal matrix with entries in
`{+1,-1}`, and `S_A^2=I`. On the other hand, repeated use of (2) gives

\[
S_A^2=(-1)^{k(k-1)/2}I.
\]

It follows that every vector in `ker(phi)` has Hamming weight congruent
to `0` or `1` modulo `4`. If this kernel contains only even-weight
vectors, all its weights must therefore be divisible by `4`.
This is a necessary condition only; no classification or sufficiency
statement is used here.

For example, three distinct labels `a,b,a+b` give a kernel relation of
weight three and cannot occur in an odd-face quotient signing. In
particular, the full-generator quotient containing every nonzero label
in `F_2^m` cannot carry an odd-face signing when `m>=2`. This also follows
by multiplying the parities of the three four-cycles on one affine
two-plane.

## Relation to the unrestricted problem

The density Hales--Jewett obstruction in
`affine-quotient-dhj-obstruction.md` applies to suitable quotient graphs
with only `O(n)` types. The present argument shows why an odd-face
normalization, even if one could establish it for some extremal family,
would not supply such a small quotient. Conversely, the quotient-size
bound says nothing against the existence of odd-face graphs on the full
cube, where there are `2^n` vertices available.

No conclusion about an arbitrary square-free graph's even-face defect
or the existence of a density-preserving normalization is established.
