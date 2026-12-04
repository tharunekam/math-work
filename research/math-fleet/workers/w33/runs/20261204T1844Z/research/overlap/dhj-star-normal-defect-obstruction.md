# Star-normal forms can have asymptotically maximal quadratic defect below half density

For dimensions `n=2^m-1` tending to infinity, there exist square-free cube
subgraphs that maximize the number of edges under every single-star change
and minimize degree energy under every equal-size single-star change, yet

\[
\rho(G_n)\longrightarrow0,
\qquad
\frac{D(G_n)}{2^n n^2}\longrightarrow\frac18.
\]

Thus an unconditional assertion `D=o(2^n n^2)` for all such local normal
forms is false. The examples are **below half density**, and they have no
claimed global edge-count extremality among arbitrary cube subgraphs.
They do not obstruct a density-qualified or global-extremizer hypothesis.
This is an ordinary mathematical deduction, not a Lean certificate.

## Quotient extremizers and their full-generator lifts

Let `q=2^m`, `m>=1`, and let `V=F_2^m`. Among all simple undirected graphs
`H` on `V` avoiding every four-cycle supported on an affine two-plane,
choose one with maximum edge count and then minimum `sum_y d_H(y)^2`.
The choice exists because this class is finite.

Index the `n=q-1` cube directions by all nonzero vectors `a` of `V`, and
put `phi(x)=sum_a x_a a`. This map is surjective, with equal fibers of
size `2^n/q`. Retain the cube edge in direction `a` exactly when
`{phi(x),phi(x)+a}` is an edge of `H`. Call this lift `G`.

Each quotient neighbor occurs exactly once among the directions at a
cube vertex, so `d_G(x)=d_H(phi(x))`. Every coordinate face projects to
an affine two-plane, with four distinct vertices. Conversely, each of
the three four-cycles on such a plane arises from a pair of distinct
nonzero directions. Consequently this lift is square-free exactly when
`H` has the stipulated affine-plane property.

## Every lifted star is lexicographically optimal

Fix a quotient type `y`. Distinct vertices in `phi^{-1}(y)` have cube
distance at least three: a nonzero direction cannot lie in the kernel,
and two distinct nonzero direction labels cannot sum to zero. Therefore
their neighbor sets are disjoint, no two of these centers lie on a
coordinate face, and no two center stars share an edge.

Suppose a legal star change at one vertex of type `y` increased its
edge count, or preserved that count while decreasing degree energy.
Perform the identical change in direction labels at every vertex of
that fiber. All incident patterns at these centers are the same. Since
no face contains two centers, the changes do not create any additional
interference between square constraints. Disjoint neighbor sets make
the changes in total degree energy additive.

The resulting graph is precisely the full-generator lift of a graph
`H'` obtained by replacing the star at `y` with the same selected
neighbors. It remains square-free, so `H'` still has the affine-plane
property. Edge count and degree energy of a lift are each the quotient
quantity multiplied by `2^n/q`. An improvement in the lifted graph
would therefore improve the lexicographic objective in `H`, contrary
to its choice. This proves both local normalization conditions at every
cube vertex.

## Density Hales-Jewett forces sparse quotients

The precise ordered-pair encoding and its proof are recorded in
`affine-quotient-dhj-obstruction.md`. It gives

\[
2e(H)\le c_{m,4}=o(4^m)=o(q^2),
\]

where `c_(m,4)` is the largest size of a subset of `[4]^m` containing no
combinatorial line. Hence

\[
\rho(G)=\frac{2e(H)}{q(q-1)}\longrightarrow0.
\]

The only asymptotic external input is the density Hales-Jewett theorem;
no quantitative convergence rate is asserted. A primary source is
D. H. J. Polymath, *A new proof of the density Hales-Jewett theorem*,
Annals of Mathematics 175 (2012), 1283-1327, Theorem 1.4:
https://annals.math.princeton.edu/2012/175-3/p06 .
The published PDF is
https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf .

## Exact defect limit

For any square-free spanning subgraph of `Q_n`, put `N=2^n`,
`rho=2e/(Nn)`, and `M_2=N^{-1} sum_v d(v)^2/n^2`. The face identity is

\[
\frac{D}{Nn^2}
 =\frac12\left(M_2-\rho+\frac{n-1}{4n}\right).
\]

Because `0<=d(v)<=n`, one has `0<=M_2<=rho`. Thus the lifted graphs obey

\[
\frac18-\frac1{8n}-\frac{\rho}2
\ \le\ \frac{D}{Nn^2}
\ \le\ \frac18-\frac1{8n}.
\]

Letting `m` tend to infinity proves the claimed limit. The limit `1/8`
also matches the elementary upper bound obtained by counting all faces;
the content here is that these sparse graphs still satisfy both local
star normalization conditions.

## Attribution and scope relative to existing fleet work

Archived worker w07 notes already give regular sparse star optima with
positive quadratic defect, including growing four-sibling-group examples
whose limiting coefficient is `1/32`. They also give half-density and
strictly-above-half star optima with defect of order `N n^(3/2)`. Thus
the general failure of an unconditional quadratic-defect conclusion is
not claimed as new to this session. The present deduction identifies a
different, DHJ-based quotient mechanism and the limit `1/8`.

Exact archive read references: repository `tharunekam/math-work`, ref
`research/math-fleet/cube-square-20261204`, prefix
`research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/`:

* `erdos86-general-star/counterexamples.md`, blob
  `0bb63cd6e507486cd5f409564e170af85104bd7c`;
* `erdos86-density-star/counterexample.md`, blob
  `bb4f8e2b0499c8a35c3fd90ca088f732215c659c`;
* `erdos86-density-star/no-uniform-linear-defect.md`, blob
  `dc52b65597db3d2e9ebc49b8ddc3d84313e94b30`.

The unrestricted Erdős 86 root statement remains unresolved.
