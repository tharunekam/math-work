# Three boundary faces of the matching Cayley coefficient array

Let \(k\ge2\), \(m=k+x,\ n=k+y\), \(D=k(k+1)/2\), and \(d=D-k\). Write \(F(u)=\mathbb E\exp((mn/k)uC_k)\) on integer boards. For real parameters use the rational continuation from the triangular matching recurrence. Put \(h_i=n-k+i\), and index the positive holding states by \(1\le i\le k,\ 0\le j<i\). Thus \(j\) counts cumulative deaths and the population is \(i-j\). The natural pivot scale is \(c_{ij}=mn(i-j)/(k(m-j)h_i)\). Take the normalized numerator and the Cayley polynomial used by the [integer certificate](finite-ranks/UNIT_CIRCLE_PROOF.md):
\[
 P(u)=F(u)\prod_{i,j}(1-c_{ij}u),\qquad
 V(x,y,u)=\frac{k^d}{(mn)^k}\prod_{i,j}(m-j)h_i\ P(u),\qquad
 A(x,y,t)=(1+t)^d V\!\left(x,y,\frac{t-1}{t+1}\right).
\]

For every rank \(V\in\mathbb Z[x,y,u]\), with degree at most \(d\) in each variable. At the exceptional point \(u=1\), every coefficient of \(x^a y^b\), \(0\le a,b\le d\), is strictly positive. Put \(B(x,y,s)=A(x,y,i\sqrt s)A(x,y,-i\sqrt s)\). For every \(0\le \ell\le d\) and \(0\le b\le 2d\),
\[
 [x^{2d}y^b s^\ell]B>0,\qquad [x^b y^{2d}s^\ell]B>0.
\]
These results are uniform algebraic statements. They leave the interior angular coefficients open.

## Clear one queue path

At a positive state let
\[
 q_{ij}=k(m-j)h_i-mn(i-j)u .
\]
An omitted state contributes \(q_{ij}\). A visited state contributes \(kh_i(m-i)\) on a horizon jump and \(kh_i(i-j)\) on a death jump. A zero-population state adds no holding factor. A last-stage horizon or final extinction terminates the path. Denote the product of these \(D\) factors by \(W_\sigma\), and include zero-probability branches with zero weight if \(m=k\). Then
\[
 k^k(mn)^k V=\sum_\sigma W_\sigma. \tag{1}
\]
Indeed the visit probability at each positive state splits into \((m-i)/(m-j)\) and \((i-j)/(m-j)\). Its transform contributes \((1-c_{ij}u)^{-1}\). Multiplication by the full off-diagonal pivot product cancels both denominators, leaving precisely the displayed factors. The horizon at a state of zero population carries no random cost and occurs with probability one when the row continues. This gives (1) from the [positive matching queue](ALL_RANK_PHYSICAL_ZERO_FREE.md). Proving it first for \(m,n>k\) suffices for polynomial continuation, and the jump convention also applies at the boundary.

A path visits at least one positive state in each of its \(k\) rows. Its term of degree \(r\) in \(u\) selects at most \(d\) unvisited pivots and contains \(k^{D-r}\). Hence the sum on the right of (1) has integer coefficients divisible by \(k^k\). Every factor from the \(k\) states of the last row contains \(n\), even when its \(u\) term is selected. After dividing by \(k^k n^k\) one therefore has an integer polynomial. In particular \(V\in\mathbb Z[m,n,u,1/m]\).

The integral is symmetric on transposition of positive integer boards. The pole scales also form a symmetric multiset: the substitution \(a=j,\ b=k-i\) gives \(c=mn(k-a-b)/(k(m-a)(n-b))\). The prefactor is symmetric by the same substitution. Clear denominators and use the infinite integer grid to obtain symmetry as a rational identity in \(m,n,u\). Consequently \(V\in\mathbb Z[m,n,u,1/n]\) as well. The intersection of the two localizations is \(\mathbb Z[m,n,u]\), since \(m\) and \(n\) are coprime prime polynomials. Shifting \(m,n\) by the integer \(k\) preserves integrality. Each raw factor has coordinate degrees at most one in \(m,n\), so removing \((mn)^k\) gives coordinate degrees at most \(D-k\). The count of omitted states gives the same degree bound in \(u\).

For a fixed \(n\), a path containing \(r\) deaths has degree at most \(D-r\) in \(m\) before division because every death factor is independent of \(m\). Thus \([x^{d-h}]V\) requires only paths containing at most \(h\) deaths (expand individual rational terms at \(m=\infty\)). This is a coefficient extraction rule. It provides no nonvanishing claim for a transform conditioned on a bound on deaths.

## The exceptional point at all ranks

The [complementary Laplace law](ALL_BOARD_COMPLEMENT.md) proves the atom identity
\[
 P(1)=\frac{k!}{k^k}\prod_{1\le j<i<k}(1-c_{ij}).
\]
Combining it with the prescribed normalization gives
\[
 V(x,y,1)=(k-1)!
 \prod_{j=1}^{k-1}(m-j)
 \prod_{i=1}^{k-1}h_i
 \prod_{1\le j<i<k}\bigl[k(m-j)h_i-mn(i-j)\bigr]. \tag{2}
\]
The identity for integer boards gives the same polynomial for all real surpluses. The bracketed factor has coefficients \(kj(k-i),\,kj,\,k(k-i),\,k-i+j\) on \(1,x,y,xy\), respectively. All four are positive for those interior states. Each of the \(k-1\) other row and column factors also has a positive constant and linear coefficient in its variable. The product has positive coefficients on the complete square of bidegrees \(0,\ldots,d\). In particular \([s^d]B=V(x,y,1)^2\) has positive coefficients on its complete bidegree square as well.

## The two large-dimension faces

At \(m=\infty\) the only path contributing to \([x^d]V\) has no deaths. Using (1) or taking the limit of its positive-state factors gives
\[
 L_k(y,u):=[x^d]V=
 \prod_{i=1}^{k-1}h_i\
 \prod_{j=1}^{k-1}\bigl[k-(k-j)u\bigr]\
 \prod_{1\le j<i<k}\bigl[k h_i-n(i-j)u\bigr]. \tag{3}
\]
For the cancellation, before removing \((mn)^k\) every top state \(j=0\) is visited. The other states contribute their omitted-state pivots. The final row \(i=k\) supplies \(n^k\), leaving the middle product in (3). The leading coefficient in \(m\) agrees with the leading coefficient in \(x\).

There are exactly \(d\) spectral factors in (3). A factor \(a-bu\) becomes \((a+b)+(a-b)t\) after the degree-one Cayley substitution. Its product at \(t=i\sqrt{s}\) and \(t=-i\sqrt{s}\) is
\[
 (a+b)^2+(a-b)^2s .
\]
For the final-row factors \(a=k,\ b=k-j\), both coefficients are strictly positive constants. For the interior factors \(a=k(y+i)\), \(b=(y+k)(i-j)\), both \(a+b\) and \(a-b\) have a strictly positive constant and linear coefficient as polynomials in \(y\). The remaining prefactor is \(\prod_{i<k}(i+y)^2\). Choosing any \(\ell\) of the \(d\) spectral factors to contribute \(s\) gives a polynomial positive in every \(y\)-degree from zero through \(2d\). Since only \([x^d]A\) contributes to \([x^{2d}]B\), this proves the two face claims, the second by symmetry.

For each fixed \(k\) and each fixed \(y\ge0\), all the zeros of (3) are real and at least \(k/(k-1)>1\). Indeed \(k(y+i)/((y+k)(i-j))\ge i/(i-j)\) for \(i\le k\), and the last-row bound is immediate. Hence \(V(x,y,\cdot)/x^d\) is strictly zero-free on the closed unit disk for sufficiently large \(x\), by uniform convergence to (3). This gives the anchor for a hypothetical proof excluding boundary crossings at that rank. A square-board Schur calculation is unnecessary once boundary nonvanishing for the entire connecting path has been established.

## Exact checks

The [independent integer check](check_cayley_faces.js) compares the literal triangle evaluation to a separate path enumeration at 180 triples over ranks 2 through 7, visiting 61,560 histories. It checks (2) at 204 triples and checks the entire highest finite difference against (3) at 90 rank, column and argument choices. These computations test the normalizations. The all-rank statements follow from (1)–(3).
