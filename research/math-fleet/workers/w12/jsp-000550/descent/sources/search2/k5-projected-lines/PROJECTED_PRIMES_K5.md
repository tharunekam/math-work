# New prime divisors in the projected blocks at length five

Suppose disjoint positive five-term blocks with starts $n\ge0$ and $m\ge n+5$ have the same LCM $M$. Write $x=n+3$, $y=m+3$, $F(X)=X(X^2-1)(X^2-4)$, and $aF(y)=bF(x)$ with $b/a>1$ reduced. For $\sigma\in\{-1,1\}$ and $|s|\le4$ put $L_{\sigma,s}=y-\sigma x+s$ and $M_\sigma=\operatorname{lcm}_{|s|\le4} L_{\sigma,s}$. These are the sum and difference blocks. The original $M$ divides both $M_\sigma$: every maximal prime power in $M$ has an owner in each original block, and divides both the sum and difference of its two owners.

For every noncentral site $s\ne0$, with the four exceptions indicated below across all seven ratios, its excess over the entire opposite block satisfies
\[
          L_{\sigma,s}/\gcd(L_{\sigma,s},M_{-\sigma})>10^{139}.
\]
Distinct primes can be chosen, one from each such excess. The table gives further lower bounds on the chosen bases entirely absent from the indicated LCM. The last column counts distinct primes in $\operatorname{lcm}(M_1,M_{-1})$.

| $b/a$ | Excess sites | Absent from original $M$ | Absent from opposite block | Distinct bases in union |
|---|---:|---:|---:|---:|
| $2$ | 16 | 10 | 1 | 41 |
| $3$ | 16 | 8 | 5 | 41 |
| $4$ | 14 | 7 | 0 | 39 |
| $6$ | 16 | 10 | 2 | 41 |
| $12$ | 16 | 5 | 0 | 41 |
| $3/2$ | 14 | 8 | 1 | 39 |
| $4/3$ | 16 | 8 | 0 | 41 |

At ratios $4$ and $3/2$, the sum sites $\sigma=-1,s=\pm1$ have total grid multiplicity five and are omitted. An outcome of zero in the opposite-block column is only the immediate lower bound furnished by this certificate. These are necessary conditions at every possible colliding height. The fresh primes divide the projected blocks, which can have prime divisors absent from the original equal blocks. None of these counts excludes the original equality.

## The residual factor and the auxiliary polynomials

The frozen all-height grid theorem gives $x>10^{2000}$, $1< y/x<\alpha=(b/a)^{1/5}<2$, $|y/x-\alpha|<6/x$, and $25$ pairwise coprime original packets $W_{cd}>10^{167}$ at $c,d\in\{-2,-1,0,1,2\}$. Each packet consists of full prime powers of $M$ whose owners are $x-c$ and $y-d$. The seven displayed coefficients are exactly the possible ones allowed by the normalized product reduction. We use those results with their pinned dependencies.

Fix $(\sigma,s)$ and write $L=L_{\sigma,s}$. In the univariate polynomial $aF(\sigma X-s)-bF(X)$ remove every grid factor $X-c$, retaining its full multiplicity $e_c$. The corresponding $d$ is $\sigma c-s\in[-2,2]$ and $g_c=\gcd(L,x-c)=\gcd(y-d,x-c)$. Thus
\[
  aF(\sigma X-s)-bF(X)=T(X)Q(X),\qquad T(X)=\prod_c(X-c)^{e_c}.
\]
The verifier divides by these monic polynomials over the integers and checks $Q(c)\ne0$ at all five original $c$. The four listed exceptions have $\deg Q=0$. At each of the $108$ other coefficient/site combinations, $\sum_c e_c\le4$. Since $aF(y)=bF(x)$ and $y\equiv\sigma x-s\pmod L$, the integer
\[
                  R=L/\gcd(L,T(x))
\]
divides $Q(x)$. Also $L/R\le\prod_c g_c^{e_c}$, prime by prime.

Each accepted combination supplies a nonzero $G(X,Y)\in\mathbb Z[X,Y]$ of total degree at most ten and $Y$-degree at most four. At every chosen node $(c,d)$ the checker verifies the explicit local condition
\[
      D_cG(c+t,d+w)\in (aF(d+w)-bF(c+t),(t,w)^{11e_c})
                         \subset\mathbb Z[t,w].
\]
It expands each monomial by the binomial theorem, and in increasing total degree below $11e_c$ removes each positive $w$-power in decreasing order using the nonzero linear coefficient $aF'(d)$. The pure $t$ term in each degree must then be zero. The actual multiplier denominators give $D_c$ by taking their LCM. Thus $g_c^{11e_c}\mid D_cG(x,y)$. This checks 264 jet identities using only integer and rational arithmetic. For construction, the 45 allowed monomial coefficients faced at most $11\sum e_c\le44$ rational branch-series equations. The optional PARI generator supplied an integer null vector; the checker independently verifies each supplied vector without using PARI or approximating the branch.

Let $H_0$ be the largest coefficient magnitude of $G$, and $D=\operatorname{lcm}_c D_c$. The actual integer $G(x,y)$ is nonzero. Indeed its top homogeneous part at $(1,Z)$ is a nonzero $h(Z)$ of degree at most four. The number $\alpha$ has degree five and $a\alpha$ is integral. The four other conjugates of $a^4h(\alpha)$ are bounded by $a^4 80H_0$, giving $|h(\alpha)|\ge1/(a^{20}(80H_0)^4)$. Were $G(x,y)=0$, its lower-degree terms and the derivative bound $|h'|\le5\cdot4\cdot8H_0$ on $[1,2]$ would instead give $|h(\alpha)|\le1680H_0/x$. The resulting cutoff $1680a^{20}80^4H_0^5$ has at most 1073 decimal digits in all cases, below the verified lower bound on $x$.

For each prime there is at most one $g_c$ with valuation greater than its valuation in $60$: two distinct original owners $x-c,x-c'$ differ by at most four. It follows prime by prime that $\prod_c g_c^{11e_c}$ divides $60^{44}\operatorname{lcm}_c(g_c^{11e_c})$. The latter LCM divides $D G(x,y)$, so
\[
                  (L/R)^{11}\le60^{44}D\,720H_0 x^{10}.
\]
Here $|G(x,y)|\le45\cdot16 H_0 x^{10}$. Every $L>x/360$ using $m<6b(m-n)$, $b\le12$ and $m-n-4\ge(m-n)/5$ in the difference case; the sum case is immediate.

## Removing the entire opposite block

If a divisor divides both $R$ and $L_{-\sigma,t}$ then $2x\equiv\sigma(s-t)$ modulo it. Let $q=\deg Q$ and
\[
       C=\operatorname{lcm}_{|t|\le4}
                       |2^q Q(\sigma(s-t)/2)|.
\]
Every displayed integer is nonzero in the certified cases. The divisor also divides $Q(x)$, so $\gcd(R,M_{-\sigma})\mid C$ by clearing the power of two before reduction, including at the dyadic prime. Consequently $U=R/\gcd(R,M_{-\sigma})$ divides $L/\gcd(L,M_{-\sigma})$ and
\[
 U^{11}>\frac{x}{360^{11}C^{11}60^{44}D\,720H_0}.
\]
Each checked denominator has at most 469 decimal digits. Since $x>10^{2000}$, $U>10^{139}$. In each $U$ choose a prime with exponent greater than its exponent in $\operatorname{lcm}(1,\ldots,8)$; otherwise $U$ would divide this small integer. Two distinct terms in the same bank differ by at most eight, so their choices must differ. Choices in opposite banks also differ because each chosen prime has strictly larger valuation in the corresponding bank.

If a chosen prime belongs to $M$, it divides some $x-c$ and $Q(x)$, hence belongs to the union of prime factors of the five nonzero $Q(c)$. If it occurs in the opposite bank, it belongs to the prime divisors of $C$. The checker obtains both finite allowed sets by trial division of the individual small integer evaluations. Regard them as site-to-prime bipartite graphs. Since the chosen primes are distinct, the number still in the original or opposite block is at most the corresponding matching bound. For each number in the transcript the checker produces a matching and a vertex cover of the same size and checks that the cover meets every edge. Their common size is therefore certified. At ratio $2$ the only possible originally shared choices are $2,3,5,7,11,13$, while at ratio $6$ they are $2,3,5,7,23,37$. This yields the two absence columns in the table.

Finally take $K$ to be the LCM of $|Q(c)|$ for all included sites and all five $c$ at this fixed ratio. It has at most 16 digits, and $\gcd(R,M)\mid K$ at each site: for each prime in $M$ choose a maximal owner $x-c$ and use $R\mid Q(x)$. The 25 original packets each exceed $K$, so each supplies a distinct prime $p$ with $v_p(M)>v_p(K)$. Such a prime cannot divide any chosen $U$. Otherwise $v_p(R)>v_p(M_{-\sigma})\ge v_p(M)$ and $\gcd(R,M)\mid K$ would fail. These 25 original choices and the 14 or 16 site choices prove the final column.

`python verify.py` replays the coefficient, contact, height, resultant, and finite graph certificates. `make.gp` optionally reconstructs the polynomial arrays with PARI/GP. The transcript in `verified.json` records the finite checks separately from the all-height number-theoretic deduction above.
