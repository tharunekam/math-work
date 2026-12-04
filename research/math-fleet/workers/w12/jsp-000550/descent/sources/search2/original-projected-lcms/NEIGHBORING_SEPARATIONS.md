# Two neighboring differences need an additional prime base

Assume the one-way LCM divisibility, notation and location of LARGE_HEIGHT.md, and suppose $d=[\mathbb Q((b/a)^{1/k}):\mathbb Q]=k$. Its verified bound gives, for every original pair $1\le i,j\le k$,
\[
      m^\tau<\gcd(n+i,m+j)\le m^{1/(k-3/4)},\qquad \tau=1/(4k-3),\qquad \log m>100k^{12},\quad k\ge3.
\]
Then both $\Delta-1$ and $\Delta+1$ have at least $k$ distinct prime divisors. Each also contains a divisor exceeding $m^{1/(4k)}$ in its valuation excess over the full sum block $L_H$. At the two neighboring sums there is an explicit alternative. If $k$ is even, or if $a+b$ fails to divide $2k$, each $H\pm1$ has valuation excess over $L_D$ exceeding $m^{1/(4k)}$. Otherwise each $H+t$, $t=\pm1$, shares a divisor exceeding $m^{1/(4k)}$ with the specific difference $\Delta+t k(b-a)/(a+b)$. These statements apply to hypothetical original collisions. They do not assume equality or divisibility of the projected LCMs.

For $s=1,-1$ respectively, write $T_s=\prod_{i\in I_s}(n+i)$ and define the linear $J_s$ by

| $s$ | $I_s$ | $J_s$ |
|---|---|---|
| $1$ | $1,\ldots,k-1$ | $(b-a)n+bk$ |
| $-1$ | $2,\ldots,k$ | $(b-a)(n+1)-ak$ |

Putting $m\equiv n-s\pmod{D_s}$ in $aP(m)=bP(n)$ gives $D_s\mid T_sJ_s$. Hence $R_s=D_s/\gcd(D_s,T_s)\mid J_s$. For every $i\in I_s$, $g_i=\gcd(D_s,n+i)=\gcd(m+i+s,n+i)$. The gcd of $D_s$ with the product is at most $\prod_i g_i$. From $D_s\ge\Delta/2>m/[2(k+1)b]$ and $1-(k-1)/(k-3/4)=\tau$ we get
\[
                     R_s>m^\tau/[2(k+1)b].
\]
If a divisor divides both $R_s$ and $H_t$, then $m\equiv n-s$ and $2n\equiv s-k-1-t$ modulo it. Substitution in $2J_s$ gives $s(a+b)k-(b-a)t$, which is nonzero of magnitude $<2bk$. Thus $U_s=R_s/\gcd(R_s,L_H)>m^\tau/[2(k+1)b(2bk)^{2k-1}]$ and $U_s\mid D_s/\gcd(D_s,L_H)$. Since $\log(2(k+1)b)<2k$ and $\log(2bk)<2k$ for $k\ge3$, while $(\tau-1/(4k))\log m>100k^{12}3/(16k^2)$, the asserted strict exponent follows.

For distinct $i,i'\in I_s$, $\gcd(g_i,g_{i'})$ divides $\operatorname{lcm}(1,\ldots,k)$. Also $\gcd(R_s,g_i)$ divides $|J_s(-i)|$, which is between $1$ and $2bk$; here $J_s(-i)$ denotes evaluation of the polynomial in the table at $n=-i$. For $s=1$ this value is $bk-(b-a)i>0$; for $s=-1$ its negative is $ak+(b-a)(i-1)>0$. Let $K=\operatorname{lcm}(1,\ldots,k)\prod_{i\in I_s}|J_s(-i)|$. All pairwise gcds among $R_s$ and the $k-1$ integers $g_i$ divide $K$. Its logarithm is less than $1.1k+2k(k-1)$, less than the logarithm of every one of those $k$ integers by the displayed estimates. Each integer therefore has a prime whose valuation exceeds that in $K$. These primes must be distinct, and all divide $D_s$.

For the reflected argument let $\sigma=(-1)^k$. Modulo $H_t$, $P(m)\equiv\sigma P(n+t)$. For $t=1$ remove $\prod_{i=2}^k(n+i)$, leaving $J^H_1=(\sigma a-b)n+\sigma a(k+1)-b$. For $t=-1$ remove $\prod_{i=1}^{k-1}(n+i)$, leaving $J^H_{-1}=(\sigma a-b)n-bk$. Dividing $H_t$ by its gcd with the indicated product leaves $R^H_t\mid J^H_t$ and $R^H_t>m^\tau$, since $H_t>m$ and all the stripped terms have corresponding reflected grid edges. Now $\gcd(R^H_t,D_s)$ divides
\[
                        (\sigma a-b)s+t(\sigma a+b)k .
\]
Indeed $m\equiv -n-k-1-t$ and $2n\equiv s-k-1-t$ on the intersection. When the expression is nonzero its magnitude is $<2bk$. For even $k$ it cannot vanish on $|s|<k$. For odd $k$ it vanishes exactly when $s=t k(b-a)/(a+b)$ is an integer, equivalently $(a+b)\mid 2k$ since $a,b$ are coprime. In the nonvanishing case $R^H_t/\gcd(R^H_t,L_D)>m^\tau/(2bk)^{2k-1}>m^{1/(4k)}$. In the vanishing case $2J^H_t=(\sigma a-b)(2n+k+1+t-s)$ as a polynomial identity. Thus $R^H_t\mid(a+b)D_s$, which gives $\gcd(H_t,D_s)\ge R^H_t/(a+b)>m^{1/(4k)}$.
