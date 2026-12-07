# A next-rank Fourier coefficient must recur on every large multiplicative interval

Let $a_1<a_2<\cdots$ be integers, let $\theta$ be uniform on the circle, and let $U$ be an independent uniform complex unit. Write $\xi_j=Ue^{2\pi\mathrm i a_j\theta}$ and $Z_n=(\xi_1+\cdots+\xi_n)/\sqrt n$. Identify complex numbers with two-dimensional real vectors when taking dot products. The same $\theta,U$ are used at every rank.

**Theorem.** For every fixed $D\ge1$ there is an explicit bounded smooth radial vector field $H_D$ and constants $R_D>1$, $b_D>0$, $n_D$ with the following property. If an ordinary B₃ row obeys $a_n-a_1\le Dn^3$ for every sufficiently large $n$, then every interval of integer ranks $[M,R_D M]$ sufficiently far into that range contains at least $b_D M$ ranks at which
$$
 \sqrt n\,\mathbb E[H_D(Z_n)\cdot\xi_{n+1}]\ \ge\ 1/(40D).
$$
The constants are independent of the particular row; the starting rank must also be past the onset of its cubic bound. The test uses only the first $n$ frequencies to predict the next. Global rotation cancels out of the dot product. Weighted harmonic density is positive on every interval $[M,N]$ with $N/M\to\infty$. This is a nested necessary condition for a counterexample to Erdős 41.

## An explicit radial function

Put $\lambda=1/(512D)$, $b=1+\lambda$, $f(z)=|z|^6e^{-\lambda|z|^2}$ and $\mu=6/b^4$, its expectation for a circular Gaussian of mean squared norm one. Define
$$
 \psi(x)=\frac{\mu}{x}\left[1-e^{-\lambda x}
       \left(1+bx+\tfrac12 b^2x^2+\tfrac16 b^3x^3\right)\right],
 \qquad H_D(z)=2\psi(|z|^2)z .
$$
Use the removable value $\psi(0)=-\mu$. If $\phi(z)=\int_0^{|z|^2}\psi(x)\,dx$, then $\nabla\phi=H_D$. All positive-order derivatives needed below are bounded: near zero use the convergent Taylor expansion, and at infinity $\psi(x)=\mu/x$ up to exponentially decreasing terms times powers of $x$. In particular $|\phi(z)|\le C_D(1+|z|)$.

For $L=\tfrac14\Delta-\tfrac12z\cdot\nabla$ one has $L\phi=f-\mu$ exactly. In radial coordinates this is
$$
 x\psi'(x)+(1-x)\psi(x)=x^3e^{-\lambda x}-\mu .
$$
Differentiate $x e^{-x}\psi(x)=\mu[e^{-x}-e^{-bx}(1+bx+(bx)^2/2+(bx)^3/6)]$ to verify it, using $\mu b^4/6=1$.

## A summed identity uniform over all increasing rows

Write $c_n=\mathbb E[H_D(Z_n)\cdot\xi_{n+1}]$. For all $1\le M\le N$, for **every** distinct frequency row,
$$
 \sum_{n=M}^N \frac{c_n}{\sqrt n}
   =\sum_{n=M}^N \frac{\mu-\mathbb E f(Z_n)}{n} + O_D(1).
$$
The error is uniform in both endpoints and the row.

To see this use $Z_{n+1}=\sqrt{n/(n+1)}Z_n+\xi_{n+1}/\sqrt{n+1}$. Expand $\phi(Z_{n+1})-\phi(Z_n)$ through second order. The increment is deterministically $O(n^{-1/2})$ since $|Z_n|\le\sqrt n$. Its third-order remainder is summable. The drift coefficient is $-1/(2n)+O(n^{-2})$ and the noise coefficient is $1/\sqrt n+O(n^{-3/2})$. The mixed quadratic terms contribute $O_D(n^{-3/2})$ in expectation since $\mathbb E|Z_n|^2=1$. The trace part of the remaining Hessian term is $\Delta\phi(Z_n)/(4n)$. Its traceless part is
$$
 \frac{1}{4n}\operatorname{Re}\mathbb E[B(Z_n)\xi_{n+1}^2],\qquad
 B=\phi_{11}-\phi_{22}-2\mathrm i\phi_{12}.
$$
This term need not vanish at a single rank. Its sum over any interval is bounded. Group ranks into $j^2\le n<(j+1)^2$ and freeze $B$ at $m=j^2$. Orthogonality gives
$\|Z_n-Z_m\|_2^2=2-2\sqrt{m/n}\le(n-m)/m$.
The Lipschitz bound for $B$ makes the error of freezing $O_D(j^{-3/2})$ over this block. The frozen error obeys the same estimate by Cauchy–Schwarz and orthonormality of the distinct frequencies $\xi_{n+1}^2$, since $(\sum_{\rm block}n^{-2})^{1/2}=O(j^{-3/2})$. The bounds also apply to partial end blocks. Summation, telescoping, and the uniform bound on $\mathbb E|\phi(Z_n)|$ prove the identity.

For a B₃ row in the stated diameter budget,
$$
 \mathbb E f(Z_n)\le6-\frac{9}{64D}(1-e^{-3\lambda n/4}).
$$
Indeed the exact normalized sixth moment is at most six. On $|\theta|\le1/(6Dn^3)$, rotating about the middle frequency leaves real part at least $\sqrt3\,n/2$ before normalization. This gives the displayed deficit. Also $\mu\ge6-24\lambda=6-3/(64D)$. For $n\ge1024D$ the difference $\mu-\mathbb E f(Z_n)$ is at least $1/(20D)$. Consequently the left side of the summed identity is at least $(1/(20D))\sum_{M\le n\le N}1/n-O_D(1)$ on every sufficiently late interval.

## A square-sum estimate using the Sidon property

For a Sidon row and any fixed smooth $H:\mathbb C\to\mathbb C$ with bounded value and bounded first two real derivatives,
$$
 \sum_{M\le n<2M}|\mathbb E[\overline{H(Z_n)}\,\xi_{n+1}]|^2\le C_H
 \quad\text{for every dyadic }M .
$$
The uniformity in $M$ needs the distinct positive differences and distinct unordered pair sums. A direct use of the bound on $H$ at each rank would not give it.

At level $j$ of the binary partition of $[M,2M)$ let $r$ be the left endpoint of a parent and $s$ the start of its right child, of length $\ell=M/2^j$. Passing from $H(Z_r)$ to $H(Z_s)$ changes the estimate only for ranks in that right child. For its left child the two starts coincide. Taylor expansion in real coordinates gives
$$
 H(Z_s)-H(Z_r)=
  \frac{A_r}{\sqrt s}\sum_{r<i\le s}\xi_i+
  \frac{B_r}{\sqrt s}\sum_{r<i\le s}\bar\xi_i+E_{r,s},
 \qquad \|E_{r,s}\|_2\le C_H\ell/M .
$$
Here $A_r,B_r$ are the two complex coefficients of the real derivative of $H$ at $Z_r$. They are bounded Lipschitz functions of $Z_r$. The normalization change contributes $O_H(\ell/M)$ in $L^2$. For the quadratic Taylor remainder, the Sidon fourth-moment identity gives $\mathbb E|\sum w_i\xi_i|^4\le2(\sum|w_i|^2)^2$, applied to $Z_s-Z_r$. The starting term $H(Z_M)$ costs at most its $L^2$ norm by Bessel's inequality. At a given level the squared coefficients of all remainder terms against their own child ranks sum to $O_H(\ell/M)$ by the same inequality.

For the first linear term, Cauchy–Schwarz over its at most $\ell$ inputs bounds the sum of squared coefficients on the whole level by
$$
 \frac{\ell}{M}\sum_J\|\Pi_J A_{r(J)}\|_2^2.
$$
Here $J$ runs over right children and $\Pi_J$ projects onto the span of the characters $\xi_{n+1}\bar\xi_i$ with $n\in J$, $r<i\le s$. All of them are distinct positive differences, including across children, since $n+1>i$ and the row is Sidon. Thus the projections are mutually orthogonal. The conjugate term has the same bound with the characters $\xi_{n+1}\xi_i$ instead: their unordered pair sums are distinct. There is no requirement that the two families be mutually orthogonal to each other.

For completeness the moving functions inside those projections cost at most $C_H(1+j)^2$ in squared norm. Write each $A_{r(J)}$ as $A_M$ plus the successive changes between starts of its ancestors. For a fixed ancestor depth $k$ group child projections by that ancestor. Orthogonality bounds the sum of their squared norms by the squared norm of the single corresponding change. Each change has squared norm $O_H(2^{-k})$ by Lipschitz continuity and the second-moment increment bound. There are at most $2^k$ ancestors, hence a uniformly bounded squared cost per depth. The triangle inequality in the direct sum over children gives $C_H(1+j)$ in norm, as claimed; the same proof works for $B$. Therefore level $j$ contributes at most $C_H(1+j)2^{-j/2}$ in the $\ell^2$ norm of the coefficient vector. Summing this convergent series through the singleton level proves the square-sum estimate.

## Positive frequency of predictable successors

Set $d_n=\sqrt n\,c_n$, $\delta=1/(20D)$ and $L_{M,N}=\sum_{n=M}^N1/n$. The sum identity gives $\sum d_n/n\ge\delta L_{M,N}-O_D(1)$. The square-sum estimate for $H_D$, summed over the dyadic intervals intersecting $[M,N]$, gives $\sum d_n^2/n\le C_D(1+L_{M,N})$. Let $S$ be the ranks with $d_n\ge\delta/2$. By Cauchy–Schwarz,
$$
 \delta L_{M,N}-O_D(1)
 \le \tfrac12\delta L_{M,N}
    +\left(C_D(1+L_{M,N})\sum_{n\in S\cap[M,N]}1/n\right)^{1/2}.
$$
Thus $\sum_{n\in S\cap[M,N]}1/n\ge c_D L_{M,N}-O_D(1)$ for some $c_D>0$. Choosing a sufficiently large fixed $R_D$ and $N=\lfloor R_D M\rfloor$ leaves a positive lower bound on this sum. Each summand is at most $1/M$, proving the claimed number of individual ranks.

The ordinary B₃ hypothesis annihilates the raw linear, cubic and quintic radial predictors $z,z|z|^2,z|z|^4$ against the next frequency. The bounded, nonpolynomial $H_D$ is forced to behave differently. The remaining root issue is to exclude this persistent nonlinear correlation under the same physical cubic cap. The summed identity alone cannot bound the global height of a sequence. See [the finite-block obstruction](BoundedRadialBlockCorrelation.md) for the complementary single-window test.
