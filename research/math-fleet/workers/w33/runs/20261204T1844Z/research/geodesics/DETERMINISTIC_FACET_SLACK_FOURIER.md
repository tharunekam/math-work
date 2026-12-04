# Deterministic facet slack and uniform Fourier delocalization

This is an addendum to `../overlap/facet-cloning-degree-fourier-gap.md`.
That note already uses the face-density Fourier expansion to control
fixed low orders, near-top orders, and individual coefficients via
global facet cloning. The additional point here is an exact **two-block
extremal slack** that is uniform over every split, including growing
middle orders and deterministically chosen free coordinates.
`GLOBAL_DIRECTIONAL_DENSITY_STABILITY.md` already proves concentration
of directional marginals and stronger fixed-codimension per-vertex
facet estimates along a flat subsequence. Those results are not claimed
again here; the new assertions below distinguish all near-extremizing
sequences from the selected flat subsequence.

Write `rho_k=ex(Q_k,C4)/(k*2^(k-1))` and `b_k=k rho_k` for k>=1;
set b_0=0. For a square-free H in Q_n, write `a_i(x)` for its direction
indicators, `p_i=E a_i`, `d=sum_i a_i`, and `b(H)=E d=sum_i p_i`.
The extremal gap is `eta=b_n-b(H)>=0`. Face averaging gives the
nonincreasing sequence `rho_k` with limit lambda.

## Exact slack for any fixed coordinate partition

Let I and J partition the coordinates, with sizes k and s=n-k. Define

\[
F_I(y)=\mathbb E_{x_I}\sum_{i\in I}a_i(x_I,y),\qquad y=x_J.
\]

This is the mean degree in the k-dimensional face obtained by fixing
the J bits. Thus `0<=F_I(y)<=b_k` and `E F_I=sum_(i in I)p_i`.
Likewise `sum_(j in J)p_j<=b_s`. Define the two nonnegative deficits

\[
\delta_I=b_k-\sum_{i\in I}p_i,\qquad
\delta_J=b_s-\sum_{j\in J}p_j.
\]

They satisfy the exact relation

\[
\boxed{\quad \delta_I+\delta_J=b_k+b_s-b_n+\eta.\quad}
\tag{1}
\]

For a global extremizer, eta=0. The same formula holds for arbitrary
near-extremizers with their explicit gap. In particular b_n<=b_k+b_s.
Since `b_k-F_I` is nonnegative with mean delta_I,

\[
\operatorname{Var}(F_I)\le(b_k-\delta_I)\delta_I,
\qquad
\mathbb E|F_I-b_k|=\delta_I.
\tag{2}
\]

No randomization over the choice of the free coordinate set is needed.

## Every individual nonconstant degree Fourier coefficient is o(n)

For nonempty proper S, choose J=S and I its complement. The degree
Fourier coefficient on S equals the full-S coefficient of F_I:
`a_j` has zero coefficient on S for j in S because it is independent
of its own bit, and averaging the remaining indicators over I
preserves their S coefficient. The nonnegative function `b_k-F_I`
has coefficient `-dhat(S)`, so

\[
\boxed{\quad
|\widehat d(S)|\le\delta_I
\le b_{|S|}+b_{n-|S|}-b_n+\eta.
\quad}
\tag{3}
\]

The full-set coefficient is zero by own-coordinate invariance of every
edge indicator. Let `r_j=b_j-lambda*j`. Then r_j>=0 and r_j=o(j).
For global maximizers,

\[
0\le b_s+b_{n-s}-b_n=r_s+r_{n-s}-r_n
\le2\max_{0\le j\le n}r_j=o(n)
\]

uniformly in s: split the maximum at a fixed cutoff and then use
`r_j<=epsilon*j` beyond it. Hence any maximizing or asymptotically
maximizing sequence (`eta=o(n)`) satisfies

\[
\boxed{\qquad
\max_{\varnothing\ne S\subseteq[n]}
|\widehat d(S)|/n\longrightarrow0.
\qquad}
\tag{4}
\]

In particular a quadratic amount of degree variance cannot concentrate
in a bounded number of Fourier characters, even if their supports
have intermediate size proportional to n and depend on the graph.
Combining (4) with the previously known low/top order bounds shows
that quadratic variance, if present, must be **diffuse** across an
unbounded number of middle-order coefficients. This does not bound
their total squared mass.

## Uniformity for deterministic linear-size free blocks

Fix theta>0 and consider any I with `k>=theta*n`. Equation (1) gives
`delta_I=o(n)` uniformly for asymptotically maximizing graphs. Thus
(2), divided by k or k^2 as appropriate, proves

\[
\sup_{|I|\ge\theta n}
\mathbb E_y\left[(F_I(y)/|I|-\lambda)^2\right]\longrightarrow0.
\tag{5}
\]

Indeed the centered mean-square error from `rho_k=b_k/k` is at most
`b_k delta_I/k^2=o(1)`, and `rho_k` converges uniformly to lambda on
this range of k. This holds for a free block selected after observing
H, as long as its coordinate set is fixed independently of the bits y
being averaged. It does not allow selecting an exceptional y separately
for every vertex.

For comparison, the cited marginal-stability note proves a still
stronger uniform-in-I density conclusion for **arbitrary growing** k
along its specially chosen flat subsequence. Equation (5) only requires
linear-size k, but applies along every near-extremizing sequence.

## Every individual facet at logarithmic codimension

For an exact maximizing H and `k=n-s>=1`, checkerboard extension of a
maximizing Q_k graph gives `b_n>=b_k+s/2`: clone that graph in every
facet and use the universal checkerboard in all s added directions.
Each new direction has half its edges and all mixed faces are safe.
Consequently

\[
\delta_I=b_k-b_n+\sum_{j\in J}p_j
\le\sum_{j\in J}(p_j-1/2)\le s/2.
\]

The nonnegative gap `b_k-F_I(y)` has 2^s possible, equiprobable y
values. Its largest value is at most 2^s times its mean. Thus, for
every individual face and every deterministic choice of its fixed
coordinates,

\[
0\le b_k-F_I(y)\le s\,2^{s-1}.
\tag{6}
\]

In particular if `s*2^s=o(n)`, then **all** codimension-s faces of any
exact global maximizer have edge density `lambda+o(1)`, uniformly,
without choosing a flat subsequence or random fixed bits. This is a
density-scale statement. It does not give the stronger `o(1)` absolute
mean-degree deficit obtained on typical fixed-codimension restrictions
along the flat subsequence in the marginal-stability note.

## Scope for the original problem

All conclusions use extremal-density convergence, not the value of
lambda. They remain consistent with a hypothetical lambda>1/2 and
with a regular dense counterexample. They supply precise restrictions
on coordinate and spectral concentration, not a proof that the mean
surplus or the full variance vanishes at the required scale.
