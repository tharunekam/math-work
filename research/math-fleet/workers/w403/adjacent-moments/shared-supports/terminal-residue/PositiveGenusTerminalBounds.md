# Positive genus and an explicit terminal-order bound

Let $g\ge2$ be an even gap between the positive factorial orders $p$ and $p+g$ in the W403 comparison. Let $2^J$ be the leading dyadic ratio, $b=\gcd(g,J)$, $k=g/b$, and $M=2^R$ the common minimum weight. Set $F(X)=\prod_{i=1}^g(X+i)$. Write $Q_{k,b}$ for the polynomial part of the monic Laurent expansion of $F^{1/b}$ at infinity. The prior leading estimates give $F(p)/2<2^J<2F(p)$ and $pM|2^J-F(p)|<2\max(2^J,F(p))$. They use no adjacency or upper support bound. [Terminal comparison](../TerminalRootSeparation.md)

**Theorem.** Every moment equality under these hypotheses satisfies
$$
 2^R\le \exp\bigl(g^{412g^5}\bigr)\,p^{\,g/\gcd(g,J)-1}.
$$
For odd $b$ and $k=2^a\ge4$, the polynomial $Q_{k,b}$ has at least four distinct zeros of odd multiplicity. If $Q_{k,b}(p)$ is an odd power of two, then
$$
 \log p\le (4k)^{212k^4}(10g^4)^{50k^5}\le g^{410k^5}
 \qquad (g\ge8).
$$
Here and below the logarithm and exponential are natural. The explicit constants permit a uniform comparison at extreme orders and do not exclude the unresolved smaller orders in the registered inequality. The prior terminal-polynomial argument obtained an effective $C_g$ without evaluating the general greatest-prime-factor cutoff.

## A lower valuation for odd root orders

For every odd $b$, every $k=2^a\ge4$, and every integer $p$,
$$
 \nu_2(Q_{k,b}(p))\ge k-1 .
$$
The value zero is assigned infinite valuation. The identity
$$
 Q_{k,b}(p)=[z^k]\prod_{j=1}^{bk}(1+(p+j)z)^{1/b}
$$
follows by substituting $p+1/z$ into the expansion at infinity. Put $G(z)=\prod_{i=1}^k(1+(p+i)z)$. Splitting the $bk$ factors into $b$ blocks expresses the product under coefficient extraction as
$$
 G(z)\prod_{s=0}^{b-1}\prod_{i=1}^k
 \left(1+\frac{skz}{1+(p+i)z}\right)^{1/b}.
$$
Because $1/b\in\mathbb Z_2$, its generalized binomial coefficients are 2-adic integers. For example, approximate $1/b$ 2-adically by positive integers and take the limit of each fixed binomial-coefficient polynomial. A term of total perturbation order $n\le k$ contributes a scalar divisible in $\mathbb Z_2$ by $k^n$, multiplied by
$$
 [z^{k-n}]\frac{G(z)}{\prod_{j=1}^n(1+y_jz)},\qquad y_j=p+i_j .
$$
Repeated $i_j$ are allowed. This coefficient is the order-$n$ divided difference of $D(X)=\prod_{i=1}^k(X+p+i)$ at the nodes $0,-y_1,\ldots,-y_n$. Indeed it is $[X^{-1}]D(X)/(X\prod_j(X+y_j))$, a formula valid at repeated nodes as well. Repeatedly using the product rule for divided differences distributes $n$ first divided differences among distinct linear factors. Each such factor gives 1. The surviving factors form at most $n+1$ consecutive segments, of lengths $u_0,\ldots,u_n$ summing to $k-n$. Each segment is evaluated at one integer node. Its product is divisible by $u_j!$, including for negative and zero factors.

For each $1\le d\le a$, reducing the segment lengths modulo $2^d$ gives
$$
 \left\lfloor k/2^d\right\rfloor-\sum_j\left\lfloor u_j/2^d\right\rfloor
 \le \left\lfloor [n+(n+1)(2^d-1)]/2^d\right\rfloor=n.
$$
Summing over $d$ shows that the possible factorial valuation loss is at most $an$, exactly covered by $k^n$. As $\nu_2(k!)=k-1$, every summand has the claimed valuation.

## Four odd-multiplicity roots

If $Q_{k,b}$ were a square over $\mathbb C$, its unique monic square root would be rational and equal $Q_{k/2,2b}$. Indeed $F^{1/b}-Q_{k,b}=O(X^{-1})$ gives $F^{1/(2b)}-\sqrt{Q_{k,b}}=O(X^{-k/2-1})$ at positive infinity. The earlier doubling theorem gives $\nu_2(Q_{k/2,2b}(p))=k/2-2$ at every integer $p$, since its root order is even. Its square would have valuation $k-4$, contradicting the preceding lower bound. [Even root orders](../EvenTerminalDoubling.md)

The monic polynomial $Q_{k,b}$ is even in the centered coordinate $Y=X+(g+1)/2$. In fact $F(X)$ is a product of quadratics $Y^2-(i-(g+1)/2)^2$, and the monic expansion in $Y$ has only even powers when $k$ is even. Taking the polynomial part commutes with translation. All coefficients of $Q_{k,b}$ in the original coordinate belong to $\mathbb Z_2$ by the integral-binomial argument. Its value at the half-odd integer $X=-(g+1)/2$ has valuation $-k$, attained uniquely by the leading monomial. The center therefore has multiplicity zero. Every root occurs in a distinct reflection pair of equal multiplicity. The sum of the multiplicities of one root from each pair equals $k/2$, an even integer. Hence the number of pairs of odd multiplicity is even, and nonsquareness makes it positive. This gives at least four distinct odd-multiplicity roots, and hence positive genus after removing square factors from $y^2=2Q_{k,b}(x)$.

## Explicit height and the leading comparison

The integer $D=b^k k!\le g^k$ clears all coefficients of $Q=Q_{k,b}$. To see this, expand $(1+U)^{1/b}$ through order $k$ with $U=\prod_{i=1}^g(1+iz)-1$. For its coefficients $Q(X)=\sum_{j=0}^k q_jX^{k-j}$, the absolute binomial series is majorized coefficientwise by $(1-gz)^{-g}$. Consequently $|q_j|\le g^j\binom{g+j-1}{j}\le(2g^2)^j$, and all roots have absolute value at most $4g^2$ by the geometric series bound.

By integral primitive factorization write $DQ=c S^2 T$ with positive content $c$, primitive integral $S,T$, and squarefree $T$ of degree between 4 and $k$. If $Q(p)=2^{J/b}$, then $J/b$ is odd when $b=\gcd(g,J)$ and $k$ is even. Set $z=2^{(J/b+1)/2}$. The nonzero rational square $(Dz/S(p))^2=2DcT(p)$ is an integer, hence the square of an integer. The integer polynomial $f=2DcT$ is squarefree. Its coefficient height is at most $2D^2(1+4g^2)^k\le (10g^4)^k$ because the leading coefficient of $T$ is at most $D/c$ in magnitude. Bérczes, Evertse and Győry’s Theorem 2.2 over $\mathbb Q$ with only the infinite place now gives
$$
 \log p\le (4k)^{212k^4}(10g^4)^{50k^5}.
$$
For $g\ge8$ and $k\ge4$, use $4k\le g^2$, $10g^4\le g^6$, and $424/k+300\le406$ to obtain the stated $g^{410k^5}$. [Theorem 2.2, equation (2.6)](https://real.mtak.hu/195575/1/1301.7168v1.pdf)

For clarity, the other phases enter the final bound as follows. For $b=1$, the product of consecutive factors includes an odd factor greater than one and $|F(p)-2^J|\ge1$. For odd $k$ with $b>1$, $g$ even forces $b$ even, and the known negative valuation rules out a dyadic integer root. Every odd prime dividing $k$ gives the alternative odd-prime obstruction. For even $b$ and dyadic $k\ge2$, the exact valuation is $k-2$; equality would imply $2^J=2^{b(k-2)}\le F(p)/2$, contrary to the strict leading interval. At $k=1$, $Q=p+(g+1)/2$ is a half-integer. [Local prime obstructions](../TerminalLocalPrimes.md)

For $k=2$ and odd $b>1$, $Q=(p+(g+1)/2)^2-(g^2-1)/12$. If $3\mid g$ the second term has 3-adic valuation $-1$ and the first is 3-integral. Otherwise an equality gives
$$
 (2p+g+1)^2-2^{J/b+2}=(g^2-1)/3\ne0 .
$$
Beukers’s explicit bound on the exponent implies $p<2^{220}g^{10}$. This is much smaller than the extreme-order cutoff below. [Beukers, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf)

Finally, the coefficient sum $B=\|F-Q^b\|_1$ is at most $2(4g^2)^g$ from the coefficient bounds above. The degree of $F-Q^b$ is at most $g-k-1$. When $p>4g^2$ and $p\ge2DB$, $Q(p)>0$ and $|F(p)^{1/b}-Q(p)|\le B/p$. For every phase with $Q(p)\ne 2^{J/b}$ the rational denominator bound gives $|2^{J/b}-Q(p)|\ge1/D$. Factoring the difference of powers and using the leading inequality gives
$$
 M < 8D(p+g)^k/p \le 8(2g)^k p^{k-1}\quad(p\ge g).
$$
Let $U_g=\exp(g^{410g^5})$. For $p>U_g$ every condition in this argument holds in the $b>1$ phases, including the exclusions of polynomial-root equality. For $p\le U_g$ use the integer gap $|F(p)-2^J|\ge1$ and
$$
 M<4(g+1)^g p^{g-1}
 \le 4(g+1)^g U_g^{g-k}p^{k-1}.
$$
Both constants and the $b=1$ bound are at most $\exp(g^{412g^5})$ for $g\ge2$. This proves the advertised uniform inequality.

The independent executable evaluates monic Laurent coefficients by the differentiated formal-power-series recurrence, tests 3,636 integer arguments and checks every deletion pattern for block lengths 4, 8 and 16. [Verifier](verify-positive-genus.cjs) · [Exact replay](positive-genus-check.json)
