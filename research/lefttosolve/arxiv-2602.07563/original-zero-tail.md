# Uniform tails and the mean size of the original numerator zeros

Let \(N=k(k-1)/2\) for integer boards \(m,n\ge k\ge2\). Count multiplicities.
Write \(\zeta_h\) for the zeros in the original normalized coordinate
\(u=kz/(mn)\), and \(\lambda_h=1/\zeta_h\). There is an absolute constant
\(C\) such that, for **every** \(t>0\) and every board,
\[
  \#\{h:|\lambda_h|\le t\}\le\frac{12}{\log2} k^2t,\qquad
  \frac1N\#\{h:|\zeta_h|\ge R\}\le\min(1,C/R)\quad(R>0).
\tag{1}
\]
For sufficiently large \(k\), uniformly in both dimensions, the latter
fraction is also at least \(1/(12R)\) for
\(1\le R\le c\sqrt{k}/\log(2k)\), with an absolute \(c>0\). Consequently
\[
              \frac1N\sum_{h=1}^N|\zeta_h|=\Theta(\log k).
\tag{2}
\]
The empirical moments \(\frac1N\sum|\zeta_h|^b\), \(0<b<1\), are uniformly
integrable and converge along convergent aspect ratios to the corresponding
moments of the [reciprocal limiting law](limiting-spectral-law.md). The
threshold \(b=1\) is sharp. These statements concern the **original zeros**;
convergence in Euclidean Wasserstein orders up through four for their
*reciprocals* is a [separate result](unbounded-spectral-transport.md).

## Reverse the polynomial and keep the true path coefficients

The normalized rational matching transform is
\(F(u)=\prod_h(1-\lambda_hu)/\prod_{a}(1-au)\), with \(M=N+k\) pivot
scales \(a\). The positive holding paths have lengths \(k+j\le2k-1\).
Every positive holding scale \(\alpha\) satisfies \(1/k\le\alpha\le1\).
For each \(j\), let \(A_j\) be the sum of the path probabilities times
the products of all inverse holding scales on paths of length \(k+j\).
In particular \(A_0>0\). The [matching-specific exterior proof](exterior-zero-free.md)
gives, for every \(v>0\),
\[
                \sum_j A_j v^j/A_0\le e^{2k^2v}.
\tag{3}
\]
For clarity, with \(s=1/v\) the fixed-matching union bound gives
\(s^kF(-s)\le A_0\); the product of \(1+v/\alpha\) along any one path is
at most \(e^{2k^2v}\). These two facts imply (3), not just an asymptotic
bound as \(v\downarrow0\).

Define
\[
 T(v)=\prod_h(1-v/\lambda_h),\quad B(v)=\prod_a(1-v/a),\quad
 U(v)=\frac{F(1/v)}{(-1)^k A_0v^k}.
\]
The leading coefficient at infinity gives \(A_0=\prod_h\lambda_h/\prod_a a\),
so \(T=BU\) and \(T(0)=U(0)=1\). At a non-pole on \(|v|=r\) the
contribution to \(U\) from a length-\(k+j\) path is its nonnegative
coefficient divided by \(A_0\), times
\((-v)^j\prod(1-v/\alpha)^{-1}\). We now estimate the angular log
mean of the **polynomial** \(T\), so cancellations at poles cause no issue.

If \(0<r\le1/(2k)\), each factor has log modulus at most \(2r/\alpha\).
Combining (3) with the path length bound gives \(\log|U|\le6k^2r\).
The angular log mean of \(B\) is zero in this range, since all \(a\ge1/k\).
If \(r\ge1/(2k)\), write \(v=r e^{i\theta}\). On \(\cos\theta\le0\)
every inverse factor has modulus at most one. On the other semicircle
it has modulus at most \(1/|\sin\theta|\), for any \(r/\alpha\ge0\).
Thus (3) and the half-circle log-sine integral bound the normalized log
mean of \(U\) by \(2k^2r+(2k-1)\log(2)/2\), even if a pole lies on the
observation circle. The finitely many singularities are logarithmically
integrable for these rational functions.

Each pivot \(a_{i,j}\ge(i-j)/k\) for \(0\le j<i\le k\). Hence
\[
 \int\log|B(re^{i\theta})|\frac{d\theta}{2\pi}
 =\sum_a\log^+(r/a)
 \le k\sum_{\ell\ge1}\log^+(kr/\ell)
 \le k\int_0^\infty\log^+(kr/x)\,dx=k^2r .
\]
In the large-radius case \(k\log2\le2(\log2)k^2r\). In both cases the
normalized log mean of \(T\) is at most \(6k^2r\). Jensen's formula for
the entire \(T\) at radius \(r=2t\) counts every \(|\lambda_h|\le t\)
with weight at least \(\log2\), proving (1).

## Sharpness over a growing range

Let \(\mu\) be the empirical law of the \(\lambda_h\), and let \(\nu\) be
the continuous comparison law at the same aspect ratios. The
[quantitative estimate](quantitative-spectral-law.md) gives a coupling
with \(E\min(1,|\lambda-A|)\le\eta=C_0\log^2(2k)/k\).
In the common triangular representation, \(A\le A_{\rm square}\)
pointwise since increasing either aspect parameter to one decreases its
denominator. By the square distribution formula, for \(0<s<1\)
\[
  \nu([0,s])\ge 2s\int_0^1\frac{x(1-x)}{1-sx}\,dx\ge s/3 .
\]
For \(0<t\le1\), if \(A\le t/2\) and \(|\lambda-A|\le t/2\), then
\(|\lambda|\le t\). Markov's inequality on the coupling therefore yields
\(\mu\{|\lambda|\le t\}\ge t/6-2\eta/t\ge t/12\) whenever
\(t\ge\sqrt{24\eta}\). Substitute \(t=1/R\).

Integrating this lower tail from 1 to \(c\sqrt{k}/\log(2k)\) gives the
lower bound in (2). The uniform [outer cutoff](exterior-zero-free.md),
\(|\zeta_h|\le12k^2\), and (1) give its upper bound. For \(0<b<1\),
layer cake bounds the normalized tail \(b\)-moment beyond \(R\ge1\)
by \(C R^{b-1}/(1-b)\). This vanishes uniformly as \(R\to\infty\);
the established weak limit thus gives convergence of these moments by
truncation. Every limiting law of the original zeros has infinite first
absolute moment, since its own tail is at least \(1/(3R)\) for \(R>1\).
None of these tail estimates excludes isolated zeros inside the unit disk.
