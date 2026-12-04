# What extremal-density convergence controls in degree variance

Let `rho_n=ex(Q_n,C_4)/(n 2^(n-1))`, and let `G_n` be any global
edge maximizer. Face averaging proves that `rho_n` is nonincreasing,
so it has a limit. This note gives exact consequences for the Fourier
coefficients of the degree function. It does **not** prove that the
entire degree variance is `o(n^2)`, even if a minimum-energy maximizer
is selected. The remaining range of correlations is identified below.

All measures on cube vertices are uniform. For a graph G in `Q_n`, write

\[
a_i(x)=\mathbf1_{\{x,x+e_i\}\in E(G)},\qquad
d(x)=\sum_i a_i(x),\qquad p_i=\mathbb E a_i,
\qquad \rho=\frac{\mathbb E d}{n}.
\]

The indicator `a_i` is invariant under flipping coordinate i. With
`chi_S(x)=(-1)^(sum_(i in S)x_i)` this implies

\[
\widehat a_i(S)=0\quad(i\in S),
\qquad
\widehat d(S)=\sum_{i\notin S}\widehat a_i(S).
\tag{1}
\]

In particular `dhat([n])=0`. Parseval identifies degree variance with
the sum of `dhat(S)^2` over all nonempty sets S.

## 1. Exact sampling inequality for every square-free graph

Choose a uniformly random k-element set I of free coordinates. For the
remaining fixed bits y, let

\[
f_I(y)=\frac1k\mathbb E_{x_I}\sum_{i\in I}a_i(x_I,y).
\]

This is exactly the edge density of the corresponding k-dimensional
facet restriction. Hence `0<=f_I(y)<=rho_k`, and uniform face averaging
gives `E_(I,y) f_I(y)=rho`. Therefore

\[
\mathbb E_{I,y}(f_I(y)-\rho)^2
 \le \rho(\rho_k-\rho).
\tag{2}
\]

This also supplies the usual proof `rho<=rho_k` and the monotonicity of
the extremal sequence when G is a maximizer.

Fix a nonempty S with `s=|S|<=n-k`. Its Fourier coefficient survives in
`f_I` exactly when `I` is disjoint from S; then it is

\[
\frac1k\sum_{i\in I}\widehat a_i(S).
\]

The probability of disjointness is

\[
P_{n,k,s}=\frac{\binom{n-s}{k}}{\binom nk}.
\]

Conditional on disjointness, I is a uniform k-subset of the complement
of S. Jensen's inequality and (1) give

\[
\mathbb E\left[\left(\frac1k\sum_{i\in I}\widehat a_i(S)\right)^2
 \middle| I\cap S=\varnothing\right]
 \ge\frac{\widehat d(S)^2}{(n-s)^2}.
\]

Parseval in each fixed-I face, followed by (2), proves the exact bound

\[
\boxed{\quad
\sum_{\substack{\varnothing\ne S\subseteq[n]\\|S|\le n-k}}
 \frac{\binom{n-|S|}{k}}{\binom nk}
 \frac{\widehat d(S)^2}{(n-|S|)^2}
 \le \rho(\rho_k-\rho).
\quad}
\tag{3}
\]

The omitted constant-coefficient contribution is nonnegative: the mean
of `f_I` may depend on I, while its overall mean is rho.

## 2. Consequence of convergence for global maximizers

Fix a Fourier order cutoff r and a constant `0<theta<1`; choose
`k=floor(theta n)`. For all sufficiently large n, (3) gives

\[
\frac1{n^2}\sum_{1\le |S|\le r}\widehat d(S)^2
 \le
 \frac{\rho_n(\rho_k-\rho_n)}{P_{n,k,r}}.
\tag{4}
\]

Here `P_(n,k,r)` tends to `(1-theta)^r>0`, while both density sequences
on the right converge to the same limit. Thus

\[
\boxed{\qquad
\sum_{1\le |S|\le r}\widehat d_{G_n}(S)^2=o(n^2)
\quad\text{for every fixed }r.
\qquad}
\tag{5}
\]

No degree-energy assumption is used. This rules out a quadratic amount
of degree variance in any fixed finite range of Fourier orders.

## 3. Near-top Fourier orders have a separate universal bound

For any cube subgraph, Cauchy and (1) give

\[
\widehat d(S)^2
 \le (n-|S|)\sum_{i\notin S}\widehat a_i(S)^2.
\]

Consequently, for `0<=t<n`,

\[
\sum_{|S|\ge n-t}\widehat d(S)^2
 \le t\sum_i p_i(1-p_i)
 \le tn\rho(1-\rho)
 \le\frac{tn}{4}.
\tag{6}
\]

The first inequality simply sums Parseval for the nonconstant Fourier
coefficients of each Boolean edge indicator. Thus the top `o(n)` orders
also contribute only `o(n^2)` variance.

## 4. A further coefficient bound from global facet cloning

Now assume G is a global edge maximizer, with `n>=2`. The previous
facet-cloning note proves `p_i>=1/2` for every direction.
Fix a nonempty proper coordinate set S, of size s, and let its complement
I be the free coordinates. For every fixed bit pattern y on S, clone
the square-free restriction H_y into all `2^s` facets and fill the outer
directions by the universal checkerboard rule. All mixed faces contain
exactly one outer edge, so this is a valid square-free graph. Its mean
degree is `E[d_(H_y)]+s/2`.

Global maximality gives the pointwise bound

\[
F_S(y):=\mathbb E_{x_I}\sum_{i\in I}a_i(x_I,y)
 \le\mathbb E d-s/2.
\]

The nonnegative gap on the right has mean
`sum_(i in S)(p_i-1/2)`. Its Fourier coefficient on the full outer set S
is `-dhat(S)`, since all edge indicators with direction in S have zero
coefficient on S. The absolute value of any Fourier coefficient of a
nonnegative function is at most its mean. Therefore

\[
|\widehat d(S)|\le\sum_{i\in S}(p_i-1/2).
\tag{7}
\]

Also, for nonempty S, a Boolean indicator of mean p has Fourier
coefficient of absolute value at most `min(p,1-p)`. Using `p_i>=1/2`
in (1) yields

\[
\boxed{\quad
|\widehat d(S)|\le
\min\left\{
 \sum_{i\in S}(p_i-1/2),
 \sum_{i\notin S}(1-p_i)
\right\}.
\quad}
\tag{8}
\]

For the full set S both sides vanish. For a singleton, this recovers
the stronger first-order cloning comparison in the companion note.

## 5. What remains unproved

The weights `P_(n,k,s)` in (3) can be exponentially small when s and k
are both proportional to n. Equations (5) and (6) therefore leave a
range of orders growing with n but separated from n by a positive
fraction. Bounds on individual coefficients such as (8) do not by
themselves control the sum of their squares over that range.

This explains a gap in the proposed inference from density convergence
to full degree-variance concentration. It is not a counterexample to
that inference for actual global maximizers. No example with quadratic
variance under all the global hypotheses has been constructed here,
and the minimum-energy condition may impose additional constraints not
captured by these arguments.

The literal-cloning Q4 obstruction likewise addresses an exact finite
operation, not every possible asymptotic symmetrization. The root claim,
a full `Var(d)=o(n^2)` theorem, and a density-preserving regularization
remain unresolved in this note.
