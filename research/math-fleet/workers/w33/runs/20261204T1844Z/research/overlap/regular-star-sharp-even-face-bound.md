# The even-face operator bound is sharp on the regular star-optimal family

This is an ordinary proof companion to `regular-star-odd-edit-obstruction.md`.
It does not change that construction or assert global edge-count extremality.
It identifies the exact even-face count and signed operator norm of its family.

Let `n=2k>=4`, and write `G_n=F_n union L_n` for the graph constructed there.
We use its proved properties: `F_n` is `k`-regular, every coordinate face of
`F_n` has exactly two retained edges, `L_n` is a missing perfect matching,
and no coordinate face contains two edges of `L_n`. Thus `G_n` is
`(k+1)`-regular and every face contains two or three retained edges.

## Exact incidence count at each vertex

Fix a vertex `v`. Its matching edge lies in exactly `n-1` coordinate faces.
For each of the other `n-1` cube neighbors `w` of `v`, the matching edge
at `w` does not return to `v`; its direction therefore differs from the
direction of `vw`. The two edges determine a unique coordinate face
containing `v`. On that face the matching edge is not incident to `v`.

These latter faces are distinct. If two coincided, that face would contain
two different matching edges, contrary to the defining property of `L_n`.
They are also disjoint from the first collection for the same reason.
Conversely, every face containing `v` and a matching edge belongs to one
of these two collections: the matching edge is either incident to `v`,
or joins one neighbor of `v` to the opposite corner. Consequently exactly
`2(n-1)` faces through `v` contain a matching edge.

A face of `G_n` is odd precisely when it contains a matching edge. Since
the total number of coordinate faces through `v` is `binom(n,2)`, the
number of even faces is independent of `v` and equals

\[
E_v=\binom n2-2(n-1)=\frac{(n-1)(n-4)}2.
\]

In particular the average even-face count divided by `n^2` tends to
`1/2`. This family does not meet an average-even-face `o(n^2)` hypothesis.

## Exact signed operator norm

Let `S_G` have sign `+1` on retained cube edges and `-1` on omitted cube
edges. The finite-sum even-face inequality gives

\[
\|S_G f\|_2^2\le(n+2E_v)\|f\|_2^2
             =(n-2)^2\|f\|_2^2.
\]

The general finite-sum inequality is formalized as
`MathFleet.W33.EvenFaceBound.signedCube_sum_sq_le_evenFaces`; it passed
the pinned Lean and axiom checks in
[verification run 11](https://github.com/tharunekam/math-work/actions/runs/47420971372).
Here `n>=4`, so the displayed bound implies `||S_G||<=n-2`.

The gauge `tau` from the construction satisfies `S_F=D_tau A_Q D_tau`,
where `D_tau` is the diagonal sign matrix and `A_Q` is unsigned cube
adjacency. Every matching edge was omitted in `F_n`, so its endpoints
have opposite `tau` signs. Therefore

\[
D_\tau S_G D_\tau=A_Q-2A_L.
\]

The cube is `n`-regular and `L_n` is a perfect matching. Hence the constant
vector is an eigenvector of the right-hand side with eigenvalue `n-2`.
The diagonal gauge is orthogonal, giving the matching lower bound and
the exact identity

\[
\boxed{\|S_G\|=n-2.}
\]

Thus the coefficient `n+2E_v` is attained on this family, even with all
the regularity and local star-optimality conditions already established.

## The constant vector has a different scale

Regularity gives a much smaller value on the original constant vector:

\[
S_G\mathbf1=(2(k+1)-n)\mathbf1=2\mathbf1,
\qquad \|S_G\mathbf1\|_2^2=4\,2^n.
\]

The actual density is `1/2+1/n`, whereas substituting the even-face count
into the general density estimate only gives `rho<=1-1/n`. The loss is
caused by discarding signed face cancellations. It cannot be attributed
to a failure of regularity, fixed-count energy minimization, or either
local star-optimality condition.

For the actual geometric-face defect `D=a0-a2o`, the existing count
`D/2^n=-(n-4)/8` gives `n*2^n+8D=4*2^n`, exactly agreeing with the
constant-vector calculation. This separates small signed scalar defect
from small unsigned even-face count and from small full operator norm.
The family remains compatible with `D=o(2^n n^2)` and with the
unrestricted density conjecture.
