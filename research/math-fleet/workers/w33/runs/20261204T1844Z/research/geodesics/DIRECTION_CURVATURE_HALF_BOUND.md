# Directional curvature inconsistency and a quantitative half-density bound

## Status and scope

These are ordinary finite proofs, independently reviewed within the run.
The underlying signed-cube estimates have passed the pinned Lean checker;
the coordinate-subset bridge and the resulting structured theorem are
being formalized separately. No novelty or unrestricted Erdős86 claim is
made. In particular, no argument here proves that arbitrary square-free
density extremizers have vanishing directional curvature inconsistency.

One finite estimate for a square-free `H` in `Q_n`, `n>=2`, is

\[
\boxed{\rho(H)\le\frac12+\frac34\theta(H)^{1/3}
                         +\frac1{2\sqrt n}.}
\tag{1}
\]

The parameter `theta` measures how far the face-sign product is from being
constant over translates separately for each coordinate pair. Thus a family
with `theta(H_n)->0` has asymptotic density at most one half. The condition
allows arbitrary vertex gauges and some vertex-dependent curvature errors.
Section 6 sharpens this estimate using the curvature-variance parameter
`chi=average(q_ij(1-q_ij))`, which satisfies `theta/2<=chi<=theta`:

\[
\boxed{\rho(H)\le\frac12+\frac1{2\sqrt n}
 +\frac12\left[\frac{\chi(H)}2\left(1-\frac1n\right)\right]^{1/3}.}
\tag{1a}
\]

## 1. Definitions and the coordinate-subset inequality

Put `N=2^n`. Give a retained cube edge sign `+1` and an omitted edge sign
`-1`. Let `s_i(v)` be the sign in direction `i` at vertex `v`, and write

\[
m_i=\mathbb E_v s_i(v),\qquad
\rho=\frac12+\frac1{2n}\sum_i m_i.
\]

For `i!=j`, let `q_ij` be the fraction of parallel `(i,j)` faces having
odd sign product, namely product `-1`. Equivalently, sample `v` uniformly
and inspect its `(i,j)` face; each geometric face is sampled four times.
Define

\[
\epsilon_{ij}=\min(q_{ij},1-q_{ij}),\qquad
\theta=\binom n2^{-1}\sum_{i<j}\epsilon_{ij}.
\]

Thus `0<=theta<=1/2`, and `theta=0` means the curvature is constant over
all translates for each pair. Its constant value may depend on the pair.

For every coordinate subset `I`, the signed-cube estimate gives

\[
\left(\sum_{i\in I}m_i\right)^2
 \le |I|+2\sum_{\substack{i<j\\i,j\in I}}(1-q_{ij}).
\tag{2}
\]

To justify (2) using the existing full-cube estimate, fix the complementary
coordinates and regard the resulting fiber as a cube of dimension `|I|`.
Its average signed row sum `a_F` satisfies
`a_F^2<=|I|+2 average_v E_F(v)`, where `E_F(v)` counts even faces in the
fiber through `v`. Average over complementary fibers. Cauchy gives
`(average_F a_F)^2<=average_F a_F^2`, and the average even-face incidence
is exactly `sum_(i<j in I)(1-q_ij)`. Also
`average_F a_F=sum_(i in I)m_i`. This proves (2), with no square-freeness
assumption. Empty and singleton coordinate subsets cause no exception.

## 2. Square-freeness constrains the directional biases

Let `k_F` be the number of retained edges of a parallel `(i,j)` face.
Each edge of either direction belongs to exactly one such face, so

\[
m_i+m_j=\mathbb E_F[k_F]-2.
\]

An even face of a square-free graph has zero or two edges, and an odd
face has one or three. Therefore `k_F<=2+1_(F odd)` pointwise, giving

\[
\boxed{m_i+m_j\le q_{ij}.}
\tag{3}
\]

This is the only additional input using square-freeness in the main
threshold proof.

## 3. Exact direction-constant curvature: a positive-bias clique

Suppose `theta=0`. If a pair has even constant curvature, then `q_ij=0`,
so (3) gives `m_i+m_j<=0`. Consequently every pair of distinct directions
in `I_+={i:m_i>0}` has odd constant curvature. Applying (2) to `I_+`
gives

\[
\sum_i m_i\le\sum_{i\in I_+}m_i
 \le\sqrt{|I_+|}\le\sqrt n.
\]

Thus the exact class has the sharper finite estimate

\[
\boxed{\rho\le\frac12+\frac1{2\sqrt n},
\qquad |E(H)|\le\frac{(n+\sqrt n)2^n}{4}.}
\tag{4}
\]

No Ramsey loss or gauge classification is needed. The argument uses the
biases of the actual gauged graph. Complementary-coordinate dependence
does not enter because the pair curvature is globally constant over its
translates, and (2) already averages all complementary fibers.

## 4. The robust threshold estimate

Fix `0<t<=1/2` and put `I_t={i:m_i>t}`. For distinct `i,j` in `I_t`,
(3) gives `q_ij>2t`. The even-face fraction obeys

\[
1-q_{ij}\le\frac{\epsilon_{ij}}{2t}.
\tag{5}
\]

Indeed, if `q_ij>=1/2`, then `epsilon_ij=1-q_ij` and `2t<=1` suffices.
If `q_ij<=1/2`, then `epsilon_ij=q_ij>2t`, so the right-hand side exceeds
one. There is no uniform-translate hypothesis in this argument.

By (2),(5),

\[
\left(\sum_{i\in I_t}m_i\right)^2
 \le |I_t|+\frac1t\sum_{\substack{i<j\\i,j\in I_t}}\epsilon_{ij}
 \le n+\frac{\theta n(n-1)}{2t}.
\]

Every omitted direction has bias at most `t`; negative biases can only
decrease the total. Hence

\[
\boxed{\rho\le\frac12+\frac t2+
 \frac12\sqrt{\frac1n+\frac{(1-1/n)\theta}{2t}}}
 \le\frac12+\frac t2+
 \frac12\sqrt{\frac1n+\frac\theta{2t}}.
\tag{6}
\]

If `theta>0`, choose `t=theta^(1/3)/2`. This lies in `(0,1/2]` because
`theta<=1/2`. Using `sqrt(a+b)<=sqrt(a)+sqrt(b)` in (6) proves (1).
When `theta=0`, (1) follows directly from (4), so no division by zero
is used. In particular, any fixed positive asymptotic density excess
forces a positive amount of directional curvature inconsistency.

## 5. A secondary robust Ramsey proof

The following independent block argument also proves the qualitative
half-density conclusion, although (6) gives a substantially better rate.
Fix an integer `r>=2`, a tolerance `eta` in `(0,1]`, and a Ramsey number
`R=R(r,r)`. Color each direction pair by its majority curvature, resolving
ties arbitrarily. Mark a pair bad when `epsilon_ij>eta`. If `b` is the
number of bad pairs, then

\[
b\le\frac{\theta}{\eta}\binom n2.
\tag{7}
\]

Suppose `m>=R` coordinates remain. A uniformly sampled `R`-subset has
expected bad-pair count at most `R(R-1)b/[m(m-1)]`. When this is less
than one, some `R`-subset has no bad pairs, and Ramsey supplies a
monochromatic `r`-clique within it. Remove this block and repeat until
the sufficient condition fails. The leftover size `ell` satisfies

\[
\boxed{\ell\le R+\sqrt{R(R-1)b}.}
\tag{8}
\]

To see the bound, either `ell<R`, or the stopping inequality gives
`ell(ell-1)<=R(R-1)b`, hence `ell<=1+sqrt(R(R-1)b)`.

For a majority-odd block, the average number of even faces through a
vertex, including the average over complementary fibers, is at most
`binom(r,2)eta`. Apply the verified average-even-face density estimate
in each fiber and then use Cauchy, or concavity of square root, across
the fibers. Its total directional density is at most

\[
\frac12+\frac12\sqrt{\frac1r+\frac{r-1}{r}\eta}.
\]

For a majority-even block, (3) in face-count form gives an average of
at most `2+eta` retained edges per face. Each internal edge is counted
`r-1` times, so the block density is at most `1/2+eta/4`. For
`eta<=1`, this is bounded by the preceding majority-odd estimate.
Leftover directions have density at most one. Summing disjoint
directional edge sets therefore yields

\[
\boxed{\rho\le\frac12+
 \frac12\sqrt{\frac1r+\frac{r-1}{r}\eta}+\frac{\ell}{2n}.}
\tag{9}
\]

One can retain the extra block-fraction factor `(n-ell)/n` in front of
the square-root term. For fixed `r,eta`, equations (7),(8) give
`ell/n->0` whenever `n->infinity` and `theta_n->0`. Then let `eta` tend
to zero and finally `r` tend to infinity. This gives the qualitative
half-density conclusion without any simultaneous Ramsey-growth limit.

## 6. Weighted refinement via curvature variance

The coordinate-subset estimate has a weighted extension. For any
nonnegative direction weights `a_i`, put `L_a=sum_i a_i m_i`. The same
paired-face cancellation and Cauchy argument gives

\[
L_a^2\le\sum_i a_i^2+
 2\sum_{i<j}a_i a_j(1-q_{ij}).
\tag{10}
\]

This estimate requires an edge-symmetric unit signing, but does not
require square-freeness. To see it directly, let `D_i` be signed
coordinate flip and `A=sum_i a_i D_i`. Each `D_i` is self-adjoint and
has square identity. The diagonal terms of `||A1||_2^2` give
`sum_i a_i^2`. In the paired off-diagonal term for `i,j`, the sum of
the two sign products is zero on an odd face and at most two on an
even face. Thus `||A1||_2^2` is bounded by the right side of (10),
where the norm uses uniform vertex measure. Finally,
`L_a=<1,A1>` and `||1||_2=1` give (10) by Cauchy.

For the actual signing of a square-free graph, set

\[
x_i=\sqrt{(m_i)_+},\quad
M=\sum_i x_i^2=\sum_i(m_i)_+,\quad
L=\sum_i x_i^3,\quad
V=\sum_{i<j}q_{ij}(1-q_{ij}),\quad
\chi=V/\binom n2.
\]

When both marginals are positive, (3) and the arithmetic-geometric
mean inequality give

\[
2x_i x_j\le m_i+m_j\le q_{ij}.
\]

When either marginal is nonpositive, `x_i x_j=0`. Multiplying by the
nonnegative even-face fraction and summing in (10) therefore gives

\[
L^2\le M+V.
\tag{11}
\]

The required power-mean comparison follows from two elementary Cauchy
inequalities, so no fractional-power analytic machinery is necessary:

\[
M^2=\left(\sum_i x_i^{3/2}x_i^{1/2}\right)^2
 \le L\sum_i x_i,
\qquad
\left(\sum_i x_i\right)^2\le nM.
\]

For `M>0`, squaring the first inequality, using the second, and
dividing by `M` yields `M^3<=nL^2`; for `M=0`, this is immediate.
Together with (11), this proves the exact cubic constraint

\[
\boxed{M^3\le nM+nV.}
\tag{12}
\]

In particular,

\[
M\le\sqrt n+(nV)^{1/3}.
\tag{13}
\]

Indeed, if `M<=sqrt(n)` this is immediate. Otherwise,
`(M-sqrt(n))^3<=M(M-sqrt(n))(M+sqrt(n))=M^3-nM<=nV`.
Since `sum_i m_i<=M`, (13) gives (1a). Its coefficient on `chi^(1/3)`
is at most `2^(-4/3)`, improving the threshold coefficient `3/4`.
Also `q(1-q)=epsilon(1-epsilon)` with `0<=epsilon<=1/2`, so

\[
\theta/2\le\chi\le\theta\le1/2,
\qquad 0\le\chi\le1/4.
\]

There is a particularly simple scalar consequence. Put
`b=(2rho-1)_+`. Because `0<=b<=M/n<=1`, (12) implies

\[
\boxed{b^3\le\frac1n+\frac{1-1/n}{2}\chi.}
\tag{14}
\]

The inequality uses `M<=n`, which follows from `m_i<=1`. Thus
`chi<=1/4` recovers the asymptotic density upper bound `3/4`.
More usefully, if `rho>=1/2+delta`, `delta>0`, then for every `n>=2`,

\[
\chi\ge\frac{16\delta^3-2/n}{1-1/n}.
\tag{15}
\]

Consequently a family with a fixed density excess `delta` has
`liminf chi>=16delta^3`. The finite correction in (15) is necessary;
the expression `chi>=16delta^3` is an asymptotic consequence, not an
unqualified finite assertion. Conversely, `chi_n->0` gives the
half-density conclusion. Neither (12) nor the measured finite
inequalities assert that this premise holds for unrestricted
extremizers.

## 7. Examples, verification, and the remaining gap

Arbitrary vertex gauges preserve the face products, and both arguments
allow the resulting directional biases to vary freely. The regular
matching family in `regular-star-odd-edit-obstruction.md` also has
`theta_n->0`: only pairs involving one of four special directions can
have nonconstant curvature, so only `O(n)` of the `binom(n,2)` pairs
contribute. This family has almost all faces even and does not satisfy
an average-even-face `o(n^2)` condition. Thus the present criterion
strictly extends that earlier sufficient condition in a relevant way.

The independent checker `check_curvature_bias.py` exhausts all graphs
in dimensions two and three. It verifies 32,832 coordinate-subset
bounds, 8,721 square-free pair-bias bounds, and 11,668 threshold scalar
bounds; its exact results are in `curvature-bias-checks.json`. These
checks support the algebra but do not replace the general proof or the
planned Lean formalization. The extended checker additionally verifies
110,736 weighted-direction bounds for all direction weights in {0,1,2},
and 2,917 exact cubic inequalities (12), over all the same finite graphs.
These are finite exact checks, not general Lean certificates for (10)-(15).

The unresolved root question is whether an unrestricted argument can
bound the relevant curvature inconsistency for suitable global density
extremizers, or provide a different certificate. None of the local star
conditions, regularity examples, or the structured theorem itself
establishes such a bound.
