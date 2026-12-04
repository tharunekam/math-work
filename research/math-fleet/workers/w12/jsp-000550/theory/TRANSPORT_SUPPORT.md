# Interpolation forces large transport packets in every cell

Let $P(X)=\prod_{t=1}^k(X+t)$, and suppose $aP(m)=bP(n)$, where the two disjoint length-$k$ blocks have common LCM $L$, $a<b$ are coprime, and $k>1$. The grid node $(-i,-j)$ corresponds to the pair $(n+i,m+j)$. Give it the packet $W_{ij}$ obtained by multiplying all maximal prime powers $q_p=p^{v_p(L)}>k$ for which this pair supplies the unique multiples of $q_p$ in the lower and upper blocks. An empty packet is 1. Every prime base is assigned to at most one node. The aggregate product $T=\prod_{ij} W_{ij}$ satisfies
$$
 T\ge \frac{L}{\operatorname{lcm}(1,\ldots,k)}
 \ge \frac{P(n)}{(k-1)!\operatorname{lcm}(1,\ldots,k)}.
 \tag{1}
$$
Indeed all omitted maximal prime powers divide $\operatorname{lcm}(1,\ldots,k)$ and the usual upper defect bound gives the second inequality.

**Theorem.** Fix $k,a,b$ in the collision reduction, and $\varepsilon>0$ rational. If the ratio $b/a$ is a proper $h$-th power for some $h>1$ dividing $k$, all solutions have an effective height bound by the separate polynomial-part argument. For each other ratio, there are effective positive constants $c,C,N$ depending on $k,a,b,\varepsilon$ such that every hypothetical collision with $n>N$ has
$$
 c n^{1/k-\varepsilon}\le W_{ij}\le C n^{1/k+(k-1)\varepsilon}
 \quad(1\le i,j\le k).
 \tag{2}
$$
In particular, taking $\varepsilon<1/k$, all $k^2$ large-prime-power packets are occupied for sufficiently large $n$. This is a necessary restriction, not an exclusion of the full-support case.

## Irreducibility and the auxiliary polynomial

Let $r=b/a$, $\alpha=r^{1/k}$. In the second case of the theorem $\gcd(k,\{v_p(r):p\mid ab\})=1$. If $\alpha$ has algebraic degree $e$, taking the field norm of $\alpha^k=r$ gives $k\mid e v_p(r)$ for each $p$, hence $k\mid e$. As $e\le k$, its degree is $k$. The leading homogeneous polynomial $aY^k-bX^k$ is irreducible over $\mathbb Q$, and therefore so is the affine polynomial
$$
 B(X,Y)=aP(Y)-bP(X).
$$
Indeed a nontrivial factorization would factor its top form.

Fix one grid node as the exceptional node. At each of the other $k^2-1$ nodes require a polynomial $H$ to vanish to order $s$ **on the curve** $B=0$. Here this means membership over $\mathbb Q[X,Y]$ in the ideal $(B,\mathfrak m^s)$, where $\mathfrak m=(X+i,Y+j)$. This condition uses at most $s$ rational linear equations. To verify it, expand $B$ in the two shifted variables at the node. Its constant term is zero, and its $Y$-derivative is $aP'(-j)\ne0$. Modulo terms of total degree $s$, solve $B=0$ successively for $Y+j$ as a rational polynomial in $X+i$ with constant term zero. The quotient by $(B,\mathfrak m^s)$ is isomorphic to $\mathbb Q[t]/(t^s)$: the recursively computed formal branch defines the substitution from left to right, and reducing $Y+j$ using its invertible linear coefficient proves the reverse description.

Polynomials of total degree $\le d$ modulo multiples of $B$ have dimension
$$
 \binom{d+2}{2}-\binom{d-k+2}{2}
 =kd+\frac{k(3-k)}2,\qquad d\ge k.
$$
Choose $s$ large and
$$
 d=\left\lfloor (k-1/k+\varepsilon)s\right\rfloor
$$
so this dimension exceeds $(k^2-1)s$. Such a choice exists because the difference grows like $k\varepsilon s$. We may reduce $\varepsilon$ first if necessary so that $\varepsilon<1/k$. The jet conditions are linear and unchanged by adding a multiple of $B$. Linear algebra therefore produces a nonzero class with integer representative $H$, $\deg H\le d$, imposing all the required jets. In particular $B\nmid H$.

For each imposed node, ideal membership and clearing denominators gives an integer $D>0$ such that $D H$ equals a polynomial multiple of $B$ plus an integral polynomial combination of the monomials $(X+i)^u(Y+j)^{s-u}$ for $0\le u\le s$. Take a common $D$ across all the nodes used. For any $q_p$ assigned to a nonexceptional node this gives $q_p^s\mid D H(n,m)$, since $B(n,m)=0$ and $q_p$ divides both offsets. This proof also covers primes dividing the derivative or the denominator $D$. The prime powers assigned to distinct primes are coprime. Therefore, writing $W$ for the exceptional packet,
$$
 (T/W)^s\mid D H(n,m). \tag{3}
$$

As $B$ is irreducible and does not divide $H$, their resultant in $Y$ is a nonzero polynomial in $X$. Its integer zeros have an effective bound, for example by the elementary Cauchy root bound after computing the resultant. Thus for all sufficiently large $n$ on this curve, $H(n,m)\ne0$. The product equation gives $(m+1)^k\le (b/a)(n+k)^k$, so $m=O_{k,a,b}(n)$ and $|D H(n,m)|\ll n^d$. Equations (1) and (3) prove $W\gg n^{k-d/s}\ge n^{1/k-\varepsilon}$. There are only $k^2$ choices for the exceptional node, so one common constant and threshold suffice. Finally $\prod_j W_{ij}\mid n+i$ in each row, because the prime bases are disjoint. Applying the lower bound to the other $k-1$ cells of that row proves the upper bound in (2). All operations involving jets, polynomials, resultants and coefficient estimates can be carried out over the rationals.

The restriction has an explicit limitation. Ordinary disjoint equal-length intervals with every cell occupied can be constructed by assigning distinct primes larger than $k$ to the $k^2$ nodes and prescribing $n+i,m+j$ divisible exactly once by each assigned prime, by the Chinese remainder theorem modulo their squares. Both starts can then be enlarged independently in their residue classes. This produces divisibility patterns, not an equal-LCM counterexample. In particular, full occupancy by itself cannot contradict disjointness or the consecutive structure.

## An unconditional consequence at length five

**Corollary.** Any disjoint length-five collision, at any start, must have at least 15 occupied cells, and hence at least 15 distinct prime divisors of the common LCM whose maximal powers exceed 5.

Work in the integer centers $x=n+3,y=m+3$. They satisfy the product equation for $F(z)=z(z^2-1)(z^2-4)$, and $1<y/x<\alpha=(b/a)^{1/5}<2$. The middle inequality follows by writing $F(z)/z^5=(1-z^{-2})(1-4z^{-2})$, which is strictly increasing for $z\ge3$. The seven admissible ratios $b/a$ are $2,3,4,6,12,3/2,4/3$, all of degree five after taking fifth roots by the norm argument above.

Suppose at most 14 cells are occupied. In centered coordinates the grid is $\{-2,-1,0,1,2\}^2$. There are 15 monomials $X^uY^v$ with $u+v\le4$. Imposing a zero at every occupied node gives an integer evaluation matrix with entries of absolute value $\le16$ and rank $\rho\le14$. Use $\rho$ independent rows and $\rho$ independent columns and append one further column. The vector of signed maximal minors on this block gives a nonzero integer kernel vector supported on at most $\rho+1$ columns. The independent rows span all the rows. By Hadamard's inequality the absolute values of its coefficients are bounded by $(16\sqrt{14})^{14}<60^{14}<10^{25}$. For rank zero use the constant polynomial 1. This yields a nonzero $H\in\mathbb Z[X,Y]$ of degree $\le4$ with coefficients of absolute value below $10^{25}$, vanishing at each occupied node.

Every assigned maximal prime power divides $H(x,y)$ by evaluation modulo the prime power, so $T\mid H(x,y)$. For $x\ge4$ equation (1) gives
$$
 T\ge \frac{(x-2)^5}{24\cdot60}\ge \frac{x^5}{46080}>
 \frac{x^5}{10^5}.
$$
On the other hand $|H(x,y)|<15\cdot16\cdot10^{25} x^4<10^{28}x^4$. Thus $H(x,y)=0$ if $x\ge10^{33}$.

Write $e=\deg H$ and $h(t)=H_e(1,t)$, where $H_e$ is its top homogeneous part. The polynomial $h$ is nonzero of degree $\le4$, so $h(\alpha)\ne0$. The number $a\alpha$ is an algebraic integer because $(a\alpha)^5=a^4b$. Hence $a^4h(\alpha)$ is an algebraic integer. All five conjugates of $\alpha$ have absolute value $\alpha<2$, and $a\le3$. Each conjugate of $a^4h(\alpha)$ has absolute value $<81\cdot 5\cdot16\cdot10^{25}<10^{29}$. Its nonzero integral norm has absolute value at least 1. It follows that
$$
 |h(\alpha)|>1/(81(10^{29})^4)>10^{-119}.
$$

As in the square-class proof, the extreme factors give $|\alpha-y/x|<6/x$. Over $[1,2]$, $|h'|\le5\cdot4\cdot 8\cdot10^{25}$. If $H(x,y)=0$, dividing through by $x^e$ bounds $|h(y/x)|$ by $15\cdot16\cdot10^{25}/x$ using all lower-degree terms (the empty sum is zero if $e=0$). The mean-value theorem then yields $|h(\alpha)|<10^{29}/x$. Therefore $x<10^{148}$ whenever $H(x,y)=0$. The weaker cutoff $x<10^{160}$ covers this and $x<10^{33}$.

Finally, any such $x$ has reduced denominator $q=x/\gcd(x,y)\le x<10^{160}$. The determinant-strip direction-and-scale proof in the companion search supplies the exhaustive finite step at this cutoff. The exact run for all seven ratios isolates the real roots at 345 decimal places and checks 1,775 candidate directions. Every disjoint scale window is empty. Thus no collision with at most 14 occupied cells is possible at any height.

The Runge packet theorem above does not require this computation. The all-height corollary uses the finite determinant-strip step as indicated.

## The tangent conditions raise the all-height length-five bound to 20 cells

**Stronger corollary.** A disjoint length-five collision would occupy at least 20 cells, and hence involve at least 20 distinct primes with maximal prime powers exceeding 5.

Suppose that there are at most 19 occupied cells. Write $B(X,Y)=aF(Y)-bF(X)$ in centered coordinates. Use the 40 monomials $X^uY^v$ with $u+v\le9$ and $v\le4$. At each occupied node $(c,d)$ impose
$$
 H(c,d)=0,\qquad (B_Y H_X-B_X H_Y)(c,d)=0.
$$
There are at most 38 linear equations over $\mathbb Q$. Their matrix is integral. The entries coming from values are at most $2^9$. At the nodes $|F'|\le24$, so $|B_Y|\le72$, $|B_X|\le288$. Both monomial derivatives have absolute value at most $9\cdot2^8$, hence all tangent-row entries have absolute value less than $10^6$. The same signed-minor argument as above produces a nonzero $H$ with coefficients of absolute value below $(7\cdot10^6)^{38}<10^{266}$. Its top polynomial $h(t)=H_e(1,t)$ again has degree at most four, because the exponent of $Y$ in the basis is at most four.

For $q_p$ assigned to $(c,d)$ both $x-c$ and $y-d$ are divisible by $q_p$. Taylor expansion of the integer polynomials to first order modulo $q_p^2$ gives
$$
 B_X(c,d)(x-c)+B_Y(c,d)(y-d)\equiv0\pmod{q_p^2},
$$
and $H(x,y)\equiv H_X(c,d)(x-c)+H_Y(c,d)(y-d)\pmod{q_p^2}$. Combining these with the tangent condition shows $q_p^2\mid B_Y(c,d)H(x,y)$. The nonzero values of $F'$ at the five nodes are $24,-6,4,-6,24$, so every $B_Y(c,d)$ divides $D=24a\le72$ in absolute value. It follows that $T^2\mid D H(x,y)$.

The earlier lower bound gives $T^2>x^{10}/10^{10}$ for $x\ge4$. On the other hand, as $0<y/x<2$ and $v\le4$,
$$
 |D H(x,y)|<72\cdot40\cdot16\cdot10^{266} x^9<10^{271}x^9 .
$$
Thus $H(x,y)=0$ whenever $x\ge10^{282}$. Every conjugate of the nonzero algebraic integer $a^4 h(\alpha)$ has absolute value $<81\cdot5\cdot16\cdot10^{266}<10^{270}$. Its norm yields $|h(\alpha)|>10^{-1082}$. For $H(x,y)=0$, the same mean-value and lower-degree estimates as above give
$$
 |h(\alpha)|<
 \big(6\cdot5\cdot4\cdot8+40\cdot16\big)10^{266}/x<10^{270}/x .
$$
Consequently $x<10^{1352}$. Thus in every case the reduced denominator is below $10^{2000}$, regardless of the selected occupied nodes.

The companion bounded strip search reruns all seven coefficient ratios with $q\le10^{2000}$ and 4,025 digits of certified root isolation. Its exact empty-result receipt supplies this second finite step.

## Consequence for rational approximation at odd lengths

For odd $k$ and a primitive coefficient ratio, the integer centers $x=n+(k+1)/2$ and $y=m+(k+1)/2$ are themselves block terms. Their common divisor $g$ is at least the central packet. Thus (2) gives $g\gg x^{1/k-\varepsilon}$ and the reduced denominator $q=x/g$ satisfies $q\ll x^{1-1/k+\varepsilon}$. The symmetric centered product has the form $z^k(1+O_k(z^{-2}))$, giving $|y/x-\alpha|\ll x^{-2}$ from the product equation. In particular, for every $\tau<2k/(k-1)$ the reduced rational center ratio $p/q=y/x$ of any sufficiently large collision satisfies
$$
 |p/q-\alpha|\ll q^{-\tau}.
$$
All constants appearing in this upper bound are effective from the interpolation proof. If an independently proved **effective** lower approximation bound for a particular $\alpha$ supplied an exponent strictly below $2k/(k-1)$, combining the estimates would yield an explicit finite denominator cutoff for that ratio. For $k=5$ the limiting exponent is $5/2$. Roth's theorem alone gives no explicit bound on the last approximant and cannot turn a bounded scan into a proof of nonexistence. No effective lower exponent below $5/2$ for the seven specific fifth roots is established here.

Replay the two finite support certificates with

    python3 k5_support_cutoff.py
    python3 k5_support_cutoff.py --exponent 2000

The latter tests 22,296 rational directions in 46,494 denominator strips, with every admissible scale window empty.
