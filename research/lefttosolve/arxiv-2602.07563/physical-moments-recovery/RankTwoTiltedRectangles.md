# Sharp cumulant bounds for every tilted rank-two rectangle

Let \(C\) be the minimum weight of a matching of size two on an \(m\times n\) matrix of independent rate-one exponentials, where \(m,n\ge2\). Put \(\lambda=mn/2\). The physical Esscher tilt \(\lambda x\) exists for every real \(x<1\). Under this tilt let \(\kappa_r(x)\) be the ordinary cumulant of \(C\), and define
\[
 H_r(x)=\frac{[\lambda(1-x)]^r\kappa_r(x)}{(r-1)!},\qquad r\ge1.
\]
The following gives the sharp envelope over both order and tilt and the shape in each variable.

| Board, up to interchange | Infimum of \(H_r(x)\) | Supremum of \(H_r(x)\) |
| --- | --- | --- |
| \(2\times2\) | \(2\) | \(3\) |
| \(2\times n,\ n>2\), with \(d=1-2/n\) | \(2\) | \(2+(1-d)d^{d/(1-d)}\) |
| \(3\times3,\ 3\times4,\ 3\times5\) | \(1\) | \(1+e^{-d_m L}+e^{-d_n L}-e^{-L}\), with \(L\) specified below |
| Every other \(m,n\ge3\) | \(1\) | \(2\) |

Every endpoint in this table is a strict bound at finite \(r,x\). On the \(3\times3\) board the supremum is \(1+\frac43\sqrt{2/3}\).

The starting transform is Wästlund's rank-two physical law. His paper gives its sole zero \(mn\) and its first pole \(mn/2\). The complete rational expression and its direct derivation from the three competing exponential clocks were also checked in the companion project review. The contribution here is the classification and optimization of the tilted cumulants of this known distribution. [Wästlund, §4.3](https://arxiv.org/abs/2602.07563) · [Earlier independent transform review](IndependentMatchingLawReview.md)

## Consecutive orders and the tilt derivative

Write \(y=1-x\), \(d_j=1-2/j\), \(b=y/(y+1)\), and \(u_j=y/(y+d_j)\). The moment generating function at physical argument \(t\) equals
\[
 \frac{1-t/(mn)}
 {(1-t/\lambda)(1-t/((m-1)n))(1-t/(m(n-1)))} .
\]
Logarithmic differentiation at \(t=\lambda x\) gives
\[
 H_r(x)=1+u_m^r+u_n^r-b^r.
\]
Repeated poles remain present with multiplicity. For \(\Delta_r(x)=H_{r+1}(x)-H_r(x)\), direct subtraction and differentiation therefore give the two identities
\[
 \frac{\Delta_r(x)}{b^r(1-b)}
   =1-\sum_{j=m,n}d_j\left(\frac{y+1}{y+d_j}\right)^{r+1},
 \qquad
 \frac{d H_r}{dx}=\frac r{1-x}\Delta_r(x).
\]
A side of length two contributes a zero summand in the first identity.

For \(2\times2\), \(H_r=3-b^r\), strictly increasing in both \(r\) and \(x\). For every other board the displayed sum increases strictly to infinity as \(r\) increases with \(y\) fixed. Its comparison with one decides every order difference. Consequently the sequence is strictly decreasing from the first order or increases and then decreases, allowing one equality between consecutive orders at the maximum. For any fixed order the sum decreases strictly in \(y>0\), from a value greater than one to \(d_m+d_n\). If \(d_m+d_n\ge1\), both the order sequence and every tilt curve are strictly decreasing throughout the entire real tilt domain. This criterion is \(1/m+1/n\le1/2\). If \(d_m+d_n<1\) and some \(d_j>0\), there is exactly one \(y_r>0\) at which the order difference vanishes. The function of \(x\) has a strict maximum at \(x_r=1-y_r\), and the order difference is positive precisely for \(y>y_r\). The thresholds \(y_r\) increase strictly with \(r\).

At the original law \(x=0\), the complete order classification is especially simple. The square \(2\times2\) increases at every order. Every \(2\times n\) with \(n>2\) increases from order one to order two and decreases strictly thereafter. Every board with \(m,n\ge3\) decreases at every order. For the last claim, each positive term of the criterion at \(r=1,y=1\) is \(4d/(1+d)^2\ge3/4\) for \(1/3\le d<1\). The thin-board calculation follows from the next formula, which gives \(y_1=\sqrt d<1\) and \(y_2=d^{1/3}+d^{2/3}>1\), because \(d\ge1/3>(2/3)^3\).

At fixed order and normalized tilt, \(H_r(x)\) decreases strictly when either board dimension increases. This follows directly because \(d_j\) increases and \(u_j\) decreases with \(j\). The sharp dimension-uniform bounds at that fixed \((r,x)\) are
\[
 1+b^r < H_r(x)\le3-b^r.
\]
The lower endpoint is approached when both dimensions diverge. The upper endpoint is attained exactly on \(2\times2\). Over all orders and tilts on boards with both sides at least three, the largest possible value is the \(3\times3\) supremum \(1+\frac43\sqrt{2/3}\). Over every board except \(2\times2\), the largest possible value is the \(2\times3\) supremum \(2+2/(3\sqrt3)\). Neither global supremum is attained at any finite tilt and order.

## Thin rectangles

For \(2\times n\), \(n>2\), let \(z=d^{1/(r+1)}\). Solving the threshold equation gives
\[
 y_r=\sum_{a=1}^r z^a,\qquad
 \max_{x<1} H_r(x)=2+\frac{(1-z^r)^{r+1}}{(1-z^{r+1})^r}.
\]
Indeed \(u_n=(1-z^r)/(1-z^{r+1})\) and \(b=z u_n\) at this maximum. The finite-order maxima increase strictly. At \(x_r\) the two consecutive values \(H_{r+1}(x_r)\) and \(H_r(x_r)\) agree, and \(H_{r+1}\) attains its strict maximum at the different point \(x_{r+1}\). Taking the limit in the displayed expression yields \(2+(1-d)d^{d/(1-d)}\), since
\[
 (r+1)\log\!\frac{1-d^{r/(r+1)}}{1-d}\ \longrightarrow\ \frac{d\log d}{1-d}.
\]
At every finite argument \(H_r=2+u_n^r-b^r>2\). Its limit is \(2\) at both ends of the real tilt interval for each fixed order.

## Rectangles with both sides at least three

Here \(0<b<\min(u_m,u_n)<1\). Thus every \(H_r>1\), and its limit at any fixed tilt is \(1\) as \(r\to\infty\). At each fixed order its limit as \(x\to-\infty\) is \(2\). For \(d_m+d_n\ge1\) strict decrease in \(x\) proves the sharp upper bound \(2\).

The remaining integer rectangles, up to interchange, are \((3,3),(3,4),(3,5)\). Let \(L>0\) denote the unique solution of
\[
 \sum_{j=m,n}d_j\,\exp((1-d_j)L)=1.
\]
The left side starts below one and increases strictly to infinity. As before the successive finite-order maxima increase strictly. To locate their limit, substitute \(y=(r+1)/s\) into the threshold sum, with \(s>0\) fixed. The sum converges to \(\sum d_j e^{(1-d_j)s}\). Strict monotonicity sandwiches \((r+1)/y_r\) between \(L-\varepsilon\) and \(L+\varepsilon\) for every sufficiently small positive \(\varepsilon\) and all sufficiently large \(r\). Hence \(u_j(y_r)^r\to e^{-d_jL}\) and \(b(y_r)^r\to e^{-L}\). This proves the sharp global supremum in the table. For \(m=n=3\), the equation gives \(L=(3/2)\log(3/2)\), which simplifies the supremum to the stated radical. In particular, each exceptional supremum exceeds \(2\), because each order increases strictly from its limiting value \(2\) at \(x=-\infty\) before attaining its maximum.

## Verification

The companion exact rational calculation expands the logarithmic derivative of the physical transform. It uses polynomial multiplication and series division to evaluate each tilted cumulant, then independently checks the closed formula and difference criterion. It covers every \(2\le m\le n\le15\), seven exact rational tilts from \(-100\) through \(99/100\), and orders 1 through 24. All 17,640 cumulants, 16,905 consecutive-order identities and 2,415 original-law shape checks passed. The table and its infinite-order extrema follow analytically from the identities above. [Executable check](check_rank_two_tilts.js) · [Exact calculation receipt](evidence/rank-two-tilts.json)
