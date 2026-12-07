# The exact first power sum of the original matching numerator zeros

Let \(m,n\ge k\ge2\), \(R=mn/k,\ H_k=\sum_{j=1}^k j^{-1}\).
Let \(\zeta_h\) denote all \(N=k(k-1)/2\) zeros of the original cleared
matching numerator in the normalized variable \(u=z/R\), with multiplicities.
Write \(\alpha_{ij}=mn(i-j)/[k(m-j)(n-k+i)]\), \(0\le j<i\le k\), for its
triangular pivot scales. Then
\[
 \boxed{\quad
 \sum_{h=1}^{N}\zeta_h=
   \sum_{i,j}\frac1{\alpha_{ij}}
    -\frac{k(1+m+n-2k)+(m-k)(n-k)H_k}{R}.
 \quad}
\tag{1}
\]
This is a power sum of the original zeros, not of the reciprocal spectrum.
Although individual zeros may be nonreal, the sum in (1) is real. With
\(p=k/m,\ q=k/n\) and Euler's constant \(\gamma\), uniformly in the board
as \(k\to\infty\) it has the expansion
\[
 \frac{1}{N}\sum_h\zeta_h
 =\left(2-p-q+\frac{pq}{3}\right)(\log k+\gamma)
       -2+\frac32(p+q)-\frac{11}{18}pq
       +O\!\left(\frac{\log(2k)}{k}\right).
\tag{2}
\]
The coefficient of \(\log k\) coincides with the density at zero of the
[continuous reciprocal-zero law](limiting-spectral-law.md). In particular
this is a diverging observable even in the square case, with coefficient
\(1/3\); when both aspect parameters tend to zero the coefficient tends
to two. The [mean *absolute* modulus](original-zero-tail.md) is uniformly
of order \(\log k\); (2) identifies the precise signed mean.

## Two coefficients at the small-cost endpoint

Write \(C\) for the physical minimum matching cost and \(M_j=\binom mj\binom nj j!\)
for the number of \(j\)-matchings, taking \(M_j=0\) when it is infeasible.
For each \(k\)-matching \(B\), let \(E_B(t)\) mean that its cost is at most
\(t\). For a single matching its cost has Gamma\((k,1)\) law, with CDF
\(t^k/k!-kt^{k+1}/(k+1)!+O(t^{k+2})\). We compute the leading correction
for multiple witnesses in the union of the \(E_B(t)\).

Every edge of an active matching has cost at most \(t\). Configurations
where active matchings together use at least \(k+2\) edges have probability
\(O_{m,n,k}(t^{k+2})\) by independence and the finite number of edge subsets.
Their multiplicities are bounded at fixed board dimensions, as required
for the same error after counting witnesses. Two different matchings with
a union of exactly \(k+1\) edges share \(k-1\) common edges. In that union
there are two possibilities.

* **One conflicting pair.** The two remaining edges share a row or a column
  with each other, and avoid the common core. Exactly two \(k\)-matchings
  are possible on this edge set. Given core sum \(s\le t\), each remaining
  edge has cost at most \(t-s\) for both to be active. Replacing the
  exponential densities by one introduces \(O(t^{k+2})\), since the
  relevant \(k+1\) coordinates are all at most \(t\). The leading
  overlap volume is \(2t^{k+1}/(k+1)!\), by the simplex integral
  \(\int_{\sum x_i\le t}(t-\sum x_i)^2\,dx\) in \(k-1\) dimensions.
  There are \(M_{k-1}[b\binom c2+c\binom b2]\) such unions, with
  \(b=m-k+1,\ c=n-k+1\). Relative to \(M_k\) the count is
  \(k(m+n-2k)/2\).
* **All \(k+1\) edges disjoint.** There are \(M_{k+1}\) unions.
  On one such union, order the \(k+1\) costs \(x_1\ge\cdots\ge x_{k+1}\)
  and put \(S=\sum_i x_i\). After counting the cheapest active witness
  once, the duplicate count is \(\sum_{r=2}^{k+1}1_{\{S-x_r\le t\}}\).
  In spacings \(y_j=x_j-x_{j+1}\) (with \(x_{k+2}=0\)), the coefficients
  of \(S-x_r\) are \(j\) for \(j<r\) and \(j-1\) for \(j\ge r\).
  Their product is \((r-1)k!\). Summing the simplex volume over all
  \((k+1)!\) orders therefore gives \(t^{k+1}/[(r-1)k!]\). The total
  duplicate volume is \(H_k t^{k+1}/k!\). Again all participating
  coordinates are \(O(t)\) on this event, so density replacement incurs
  only \(O(t^{k+2})\). Here \(M_{k+1}/M_k=(m-k)(n-k)/(k+1)\).

The duplicate contribution of two different such unions can coincide
only in the previously discarded configurations with at least \(k+2\)
active edges. Subtracting their duplicate counts from the sum of the
single-witness probabilities yields
\[
 \Pr(C\le t)= M_k\left[\frac{t^k}{k!}
   -\frac{k(1+m+n-2k)+(m-k)(n-k)H_k}{(k+1)!}\,t^{k+1}\right]
     +O_{m,n,k}(t^{k+2}).
\tag{3}
\]

For \(s\to+\infty\), integration against \(sR e^{-sRt}\,dt\) converts
(3) into
\[
 F(-s)=E e^{-sRC}
     =\frac{M_k}{(sR)^k}
       \left[1-\frac{k(1+m+n-2k)+(m-k)(n-k)H_k}{sR}
                  +O_{m,n,k}(s^{-2})\right].
\]
The tail outside any fixed neighborhood of zero is exponentially small.
On the other hand, the degree difference between the numerator and
denominator of \(F\) is \(k\). Factoring their individual linear terms at
\(-s\) gives the relative coefficient of \(1/s\) as
\(\sum_h\zeta_h-\sum_{ij}1/\alpha_{ij}\). This proves (1), including at
dimensions with common numerator/denominator factors.

## Evaluate the geometry-dependent mean

Summing first over \(i-j\) yields the exact pivot sum
\[
 \sum_{i,j}1/\alpha_{ij}
  =\sum_{i=1}^k k\left[f(i/k)H_i+p(i/k)(1-q+q i/k)\right],
 \qquad f(x)=(1-px)(1-q+qx).
\]
The subtracted term of (1) divided by \(N\) is \(O(\log(2k)/k)\)
uniformly, since \(m,n\ge k\). Write \(H_i=\log k+\log(i/k)+\gamma+O(1/i)\).
All coefficients and the first derivative of \(f\) are absolutely bounded
independently of \(p,q\). The error in the Riemann sum for \(f(x)\log x\)
is \(O(\log(2k)/k)\): integrate the first cell directly and bound variation
on \([1/k,1]\) using \(|\log x|+1/x\). The other Riemann errors are
\(O(1/k)\) before multiplication by \(\log k\), and the harmonic remainder
averages to \(O(\log(2k)/k)\). Also \(k^2/N=2+O(1/k)\).
Now \(2\int_0^1 f(x)\,dx=2-p-q+pq/3\), while direct integration gives
\[
 2\int_0^1 [f(x)\log x+p x(1-q+qx)]\,dx
 =-2+\tfrac32(p+q)-\tfrac{11}{18}pq .
\]
This proves (2). The [checker](check_signed_zero_sum.py) computes the
original recurrence polynomial independently and compares its exact Vieta
sum \(-P_{N-1}/P_N\) with (1) for the boards in the
[receipt](SIGNED_ZERO_SUM_CHECK.json). No numerical root finder is used.
