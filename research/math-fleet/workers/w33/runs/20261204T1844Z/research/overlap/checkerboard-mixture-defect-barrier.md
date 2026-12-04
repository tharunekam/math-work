# Recursive checkerboard facet mixing cannot amplify these ingredients to quadratic defect

Consider a graph in `Q_n` built recursively by the facet-gluing operation
defined below. Suppose every terminal ingredient is either:

1. a square-free graph with defect `D=0`; or
2. a regular square-free graph with mean degree at most half its dimension.

If the resulting graph has at least half the cube's edges, then

\[
\boxed{\quad D\le \frac18\,2^n n^{3/2}.\quad}
\]

This bound does not assume or prove any star optimality. It applies only
to the stated construction class. In particular, it is not a bound for
arbitrary density-qualified star optima or global cube extremizers. It
shows why repeatedly mixing the existing sparse regular and zero-defect
ingredients cannot produce a quadratic-defect counterexample.

## 1. Exact gluing operation and two affine quantities

Take square-free graphs `H_y` on the same cube `Q_k`, indexed by outer
vertices `y` of `Q_m`, where `k>=1` and `m>=1`. On `Q_(k+m)`, retain the
horizontal edges of `H_y` in the facet at `y`. Retain an outer edge in
direction j exactly when the parity of all coordinates other than j is
even. Thus all new directions use the universal checkerboard rule,
independently of which horizontal graph occupies a facet.

Every horizontal/outer face has exactly one outer edge. It therefore
has one, two adjacent, or three retained edges. Every outer/outer face
has exactly two adjacent retained edges. These faces are square-free
and contribute zero to `D=a_0-a_(2o)`. The horizontal faces retain their
original contributions. Consequently

\[
\frac{D(G)}{2^{k+m}}
 =2^{-m}\sum_y \frac{D(H_y)}{2^k}.
\tag{1}
\]

Since `k+m>=2`, each outer direction is retained at exactly half of its
sites. Put

\[
h(H)=\frac1{2^k}\sum_x d_H(x)-\frac{k}{2},
\]

the mean-degree surplus above half the dimension. Then

\[
h(G)=2^{-m}\sum_y h(H_y).
\tag{2}
\]

Recursive use of the operation therefore represents both normalized
defect and surplus as convex averages of their terminal values. If leaf
`a` has dimension `k_a`, write its weight as `p_a`, with `sum p_a=1`.
Every leaf dimension satisfies `1<=k_a<=n`. Equations (1)-(2) become

\[
\frac{D(G)}{2^n}=\sum_a p_a\frac{D(H_a)}{2^{k_a}},
\qquad h(G)=\sum_a p_a h(H_a).
\tag{3}
\]

## 2. Surplus available from a zero-defect ingredient

For any square-free graph on `Q_k`, let `V` be the variance of its vertex
degrees under the uniform vertex distribution. The exact face identity
can be written

\[
\frac{D(H)}{2^k}
 =\frac12\left(V+h(H)^2-\frac{k}{4}\right).
\tag{4}
\]

When `D(H)=0`, nonnegativity of variance gives

\[
h(H)\le |h(H)|\le\frac{\sqrt{k}}2\le\frac{\sqrt n}2.
\tag{5}
\]

No odd-face hypothesis is needed for this estimate.

## 3. Defect per unit deficit in a regular ingredient

For a regular leaf with nonpositive surplus, put `ell=-h(H)>=0`.
Its variance is zero, and nonnegative degree gives `ell<=k/2`.
Equation (4) implies

\[
\frac{D(H)}{2^k}
 =\frac{\ell^2-k/4}{2}
 \le\frac{\ell^2}{2}
 \le\frac{k\ell}{4}
 \le\frac{n\ell}{4}.
\tag{6}
\]

This inequality is valid even when the leaf's defect is negative.

## 4. The density budget proves the bound

Partition the leaves into the zero-defect class `Z` and the regular
nonpositive-surplus class `R`; a leaf satisfying both conditions can be
assigned to either class. Put `L=sum_(a in R) p_a ell_a`.
The final density assumption is precisely `h(G)>=0`. Thus (3) gives

\[
0\le\sum_{a\in Z}p_a h(H_a)-L,
\qquad
L\le\sum_{a\in Z}p_a h(H_a)
 \le\frac{\sqrt n}{2}\sum_{a\in Z}p_a
 \le\frac{\sqrt n}{2}.
\]

Combining (3) with (6) now yields

\[
\frac{D(G)}{2^n}
 =\sum_{a\in R}p_a\frac{D(H_a)}{2^{k_a}}
 \le\frac n4 L
 \le\frac{n^{3/2}}8.
\]

This also shows that arbitrarily deep reuse of graphs already built by
the same operation does not evade the bound: expand the construction
tree to its original leaves and apply the same convex-average argument.

## Relevance to the archived w07 construction

The archived w07 family uses dense zero-defect facets with positive
surplus and sparse regular facets with negative surplus, joined by
universal checkerboard outer directions. Its growing-core construction
produces defect of order `2^n n^(3/2)` at half density. The displayed
bound explains a limitation of that mixing mechanism without claiming
that its constant is sharp or that all star-normal graphs arise this way.

Exact source: repository `tharunekam/math-work`, ref
`research/math-fleet/cube-square-20261204`, path
`research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/erdos86-density-star/no-uniform-linear-defect.md`,
blob `dc52b65597db3d2e9ebc49b8ddc3d84313e94b30`.

A quadratic-defect construction by a broader method would require an
ingredient or interaction outside these hypotheses, such as a nonregular
positive-defect piece with a small mean-degree deficit, or gluing whose
new faces contribute positive defect. This ordinary proof does not
establish the unrestricted Erdős 86 claim and is not Lean verified.
