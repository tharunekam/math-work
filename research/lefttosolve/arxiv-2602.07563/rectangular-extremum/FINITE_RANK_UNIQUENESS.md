# Uniqueness between the first two poles for every aspect ratio at ranks 3 through 15

For each integer $3\le k\le15$ and every real $m\ge k+1$, the saturated matching-recurrence numerator for $(m,k)$ has exactly one zero, counted with multiplicity, in
$$
 1+\frac{m-k}{m(k-1)}<u<1+\frac{m-k+1}{m(k-2)}.
$$
In particular the zero is simple. Integer $m$ gives the matching boards. Real $m$ refers to the continuous parameter in the same recurrence polynomial. This covers the small-surplus regimes excluded by the independent [high-aspect theorem](HIGH_ASPECT_UNIQUENESS.md). The [two-pole calculation](SATURATED_FIRST_ZERO.md) identifies the interval and the genuine principal terms; the present zero count uses exact integer polynomial arithmetic.

## A polynomial Descartes count

Put $K=k-1$, $d=k(k-1)/2$, $N=k(k+1)/2$, $L=K(K-1)$, $a=k(K-1)$, and $b=K^2$. Introduce $y=z/(m-1)$, so the two endpoints become $a/L$ and $b/L$, independently of $m$. Under $y=(a+bt)/(L(1+t))$, $0<t<\infty$ bijectively parametrizes the open interval. For $V(m,y)$ equal to the original recurrence numerator times the positive diagonal factor $k!$, form
$$
 Q(m,t)=L^d(1+t)^d V\!\left(m,\frac{a+bt}{L(1+t)}\right).
$$
The certificate proves the ascending coefficients of $Q(m,\cdot)$ have exactly one change of sign for every real $m\ge k+1$, with positive constant and negative leading coefficient. Descartes' rule and continuity give exactly one positive root counted with multiplicity. All rescalings and the change of variable preserve multiplicity in the open interval.

The common denominator in the original unnormalized triangular recursion has $N$ degree-one factors in $m$ off the diagonal and the $k$ positive constant diagonal factors. At cell $(i,j)$ after $z=(m-1)y$, the maximum degree in $m$ of an incoming edge coefficient is at most its cell's denominator degree plus the change of $j-i$ on that edge. Indeed the three off-diagonal edge types (vertical, diagonal, horizontal) have respective degrees $0,1,2$, and the diagonal cells' incoming diagonal and horizontal edges have degrees $0,1$. On a path from $(0,0)$ to $(k,k)$ these changes sum to zero. Clearing the cell denominators therefore gives $\deg_m V\le N$ on the entire polynomial, coefficient by coefficient in $y$.

The checker evaluates the exact integer triangular recurrence at $N+1$ consecutive integer values of $m$ by retaining prefix-denominator-cleared numerators of live predecessors. For each node it first computes the new numerator, then multiplies every remaining live predecessor by the new denominator. At the diagonal $j=i$, this denominator is $i$ and the two edge coefficients are $z$ and $i$. Off the diagonal the denominator is $(m-j)i-(i-j)z$ and the three possible edge terms are $i$, $(m-j)i$, and $(i-j+1)(m-j)z$. The checker independently validates the constant numerator at every node sample after reaching $(k,k)$ against $k!\prod_{r+s<k}(m-r)(k-s)$. It also checks that the resulting univariate $y$ polynomial has exact degree $d$ at each of the $N+1$ nodes. The parameter-degree bound implies that every higher coefficient vanishes identically. This makes the interpolation proof valid for the full real parameter as well.

## Exact certificate on the entire half-line

At an integer anchor $M$, the samples recover $N!Q(M+x,t)$ through the identity
$$
 N!Q(M+x,t)=\sum_{j=0}^N\frac{N!}{j!}\,\Delta_m^jQ(M,t)\,x(x-1)\cdots(x-j+1).
$$
All resulting arrays have integer entries. At $M=2k+1$ the Taylor coefficients for the constant power of $t$ are all nonnegative, every other $t$ column is nonpositive throughout its Taylor coefficients, and their values at $x=0$ have the stated strict signs. Consequently every $m\ge2k+1$ has precisely the sign pattern $+, -,\ldots,-$.

For $k+1\le m\le2k+1$, convert these same coefficient polynomials in $m$ to degree-$N$ Bernstein form on the parameter interval using their Taylor expansions at $m=k+1$. Subdivide at midpoints by exact integer de Casteljau arithmetic, allowing a harmless common positive scale. On each certified leaf, all Bernstein coefficients for each successive $t$ column have strict sign $+$ and then $-$, with at most one intervening column whose sign is undetermined. The first and last columns always have strict signs $+$ and $-$, respectively. Since the Bernstein basis is nonnegative and sums to one, even a zero in the undetermined column cannot introduce another sign change. The dyadic leaves form a full binary partition, derived recursively from the entire interval.

[check_real_ranks.py](check_real_ranks.py) regenerates the real-parameter certificates with the integer recurrence in [check_finite_ranks.py](check_finite_ranks.py). Run `python check_real_ranks.py 3 15` using the Python standard library. The [receipt](REAL_RANK_RECEIPT.json) records the complete dyadic leaf sets, degree bounds and digests of the exact tail Taylor arrays. The independent normalized pivot recurrence supplied by the circle-family team agrees coefficientwise up to a common positive scalar at both $m=k+1$ and $m=2k+1$ for all thirteen ranks. The proof across each continuous parameter range comes from the polynomial sign certificates.
