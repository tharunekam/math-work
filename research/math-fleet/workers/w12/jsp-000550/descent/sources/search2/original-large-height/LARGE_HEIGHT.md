# Many distinct common prime divisors at large height

Let $k\ge3$, $n\ge0$, $m\ge n+k$, and assume $M(m,k)\mid M(n,k)$ for the LCMs of the two blocks. Write $P_k(z)=\prod_{i=1}^k(z+i)$, $P_k(m)/P_k(n)=b/a$ in lowest terms, $\alpha=(b/a)^{1/k}$, and $d=[\mathbb Q(\alpha):\mathbb Q]$. If
\[
                         \log m>100 k^{12},                               \tag{1}
\]
then each later term has at least $d$ earlier terms whose greatest common divisor with it exceeds $m^{1/(5dk)}$. All cross-block greatest common divisors are at most $m^{1/(d-3/4)}$. In particular the later LCM, which divides the earlier one, has **at least $kd$ distinct prime divisors**, with $d\ge k/\log_2 k$.

When $d=k$, including every prime length, every pair satisfies
\[
  m^{1/(4k-3)} < \gcd(n+i,m+j)\le m^{1/(k-3/4)},\qquad 1\le i,j\le k.
\]
There is a choice of $k^2$ distinct primes, one for each such pair, with a power larger than $k$ dividing both terms. Thus every term of *both* blocks contains at least $k$ distinct prime divisors. Writing $\omega$ for the number of distinct prime factors, $\Delta=m-n$ and $H=m+n+k+1$, we also have
\[
       \omega(\Delta+s)\ge k-|s|,\qquad
       \omega(H+s)\ge k-|s|,\qquad |s|<k.
\]
These are necessary conditions. There is no size ceiling on $m$ in (1), and the conditions do not prohibit arbitrarily composite integers.

## Coefficients and the asymptotic slope

Put $\lambda=\operatorname{lcm}(1,\ldots,k)<e^{1.1k}$ by Rosser–Schoenfeld, Theorem 12. The product divided by the LCM has prime valuation given by adding the excess above one in the count of multiples, at every positive prime-power level. Counts in two length-$k$ blocks differ by at most one. The excess differences vanish if $p^r>k$ or $p^r\mid k$. Under one-way LCM divisibility the LCM ratio contributes only nonpositive valuations. Thus $b\mid\lambda/k$. In particular $1\le a<b\le\lambda/k$, and $1<\alpha<3$ using the sharper $\lambda<e^{1.03883 k}<3^k$. For any $p\mid b$, taking the norm of $\alpha^k=b/a$ gives $k\mid d v_p(b)$ with $0<v_p(b)\le\log_2 k<k$. Consequently $d\ge k/\log_2 k$, $2\le d\le k$, and $d=k$ for prime $k$.

The extreme factors give $(m+1)/(n+k)<\alpha<(m+k)/(n+1)$. Hence $|m-\alpha n|<3k$ and $n>m/4$ under (1).

## A polynomial at each of the $k^2$ pairs

Write $t=d-1, h=d^2$ and
\[
 s=d(h+1)-d(d-1)/2-1
    =dh-(d-1)(d-2)/2.
\]
Then $8\le s\le k^3$, and $s/h>d-1/2$. For fixed $i,j$, use variables $U=X+i, V=Y+j$. The vector space for $G(U,V)$ has all monomials of total degree at most $h$ and $V$-degree at most $t$, hence $s+1$ coefficients.

Put $C_i=P'_k(-i)=(-1)^{i-1}(i-1)!(k-i)!$ and $B_j=\binom{k-1}{j-1}$. Let $[\ ]_{<s}$ discard all terms of total degree at least $s$. The polynomial
\[
     F=\left[\frac{B_j\lambda^s}{C_i}
            \{ aP_k(V-j)-bP_k(U-i)\}\right]_{<s}
\]
has integer coefficients. Indeed $P_k(U-i)/C_i=U\prod_{\ell\ne i}(1+U/(\ell-i))$; the denominators of each factor divide $\lambda$. Also $B_j C_j/C_i=\pm\binom{k-1}{i-1}$. This last identity permits arbitrary pairs, including pairs off the two diagonals. Each elementary symmetric sum in these fractions has absolute value at most $2^{k-1}$. Using $B_j\le2^{k-1}$ and the bounds on $a,b$, the maximum coefficient of $F$ is at most $\exp(4ks)$. Its lowest nonzero homogeneous part is linear.

Impose $[G-QF]_{<s}=0$, where $Q$ has all monomials of total degree at most $s-2$. There are $R=s(s+1)/2$ equations and $(s+1)+s(s-1)/2=R+1$ unknowns. The integral matrix has entries of absolute value at most $e^{4ks}$. At rank $r\le R$, take independent rows and columns and construct a null vector from the signed minors of these rows in $r+1$ columns. Its entries have magnitude at most $(\sqrt R e^{4ks})^R\le e^{7ks^3}$ by Hadamard's bound. (The matrix has positive rank.) It cannot have $G=0$, since the first nonzero term of any nonzero $QF$ would have total degree at most $s-1$.

Multiplying the congruence by $C_i$ shows that
\[
 C_iG-QB_j\lambda^s\{aP_k(V-j)-bP_k(U-i)\}
\]
has integer coefficients and no terms of degree below $s$. On evaluation at $U=n+i, V=m+j$, the braces vanish. Therefore, for the *whole* greatest common divisor $g=\gcd(n+i,m+j)$,
\[
                             g^s\mid C_iG(n+i,m+j).                       \tag{2}
\]

## Uniform nonvanishing and bounds

Translate to $\widetilde G(X,Y)=G(X+i,Y+j)$, and let its degree be $H_0\le h$. The maximum coefficient of the translate is at most
\[
           (s+1)(k+1)^h e^{7ks^3} < e^{9k^{10}},
\]
using the sum of absolute coefficients of each translated monomial. Its top homogeneous part at $(1,Z)$ is a nonzero polynomial $g_0(Z)$ with degree at most $d-1$. Thus $g_0(\alpha)\ne0$. The number $a\alpha$ is integral because $(a\alpha)^k=a^{k-1}b$. Therefore $a^{d-1}g_0(\alpha)$ is a nonzero algebraic integer; all its at most $d$ conjugates have magnitude at most $d\,a^{d-1}3^{d-1}e^{9k^{10}}<e^{10k^{10}}$ since every conjugate of $\alpha$ has modulus $\alpha$. The absolute norm is at least one, so
\[
                          |g_0(\alpha)|>e^{-11k^{11}}.                    \tag{3}
\]

If $\widetilde G(n,m)=0$, divide the evaluated polynomial by $n^{H_0}$ and use $m/n<4$. The lower-degree terms give $|g_0(m/n)|\le (h+1)^2 4^h e^{9k^{10}}/n$. On $[0,4]$, $|g'_0|\le (h+1)^2 4^h e^{9k^{10}}$. Consequently $|g_0(\alpha)|\le (1+3k)(h+1)^2 4^h e^{9k^{10}}/n < e^{12k^{10}}/n$. This contradicts (3), since $n>m/4$ and (1) holds. Thus the integer on the right in (2) is nonzero.

Since $|C_i|\le k^k$, $m+k\le2m$ and $G$ has at most $s+1$ coefficients, (2) gives
\[
               s\log g\le h\log m + 9k^{10}.
\]
Now $9k^{10}/\log m <1/(10k^2)$. Since $s>(d-1/2)h>(d-3/4)(h+1/(10k^2))$, this proves the claimed upper bound for every pair.

For each fixed later term $B=m+j$, one-way divisibility gives $B\mid\prod_i\gcd(B,n+i)$: each prime power of $B$ has an earlier owner. If at most $d-1$ factors were greater than $m^{1/(5dk)}$, their product would be at most
\[
            m^{(d-1)/(d-3/4)+1/(5d)} < m,
\]
a contradiction. Every one of the resulting at least $kd$ large pairs has $g>\lambda$, since (1) gives $m^{1/(5dk)}>e^{1.1k}$. It contains a prime power $p^e>k$; otherwise $g$ would divide $\lambda$. A prime used for one pair cannot be used for another: both powers would be divisible by the smallest power of that prime exceeding $k$, which has at most one owner in each block. This proves the claimed distinct-prime bound.

For $d=k$ all pairs are large and the product of the other $k-1$ factors in its row is at most $m^{(k-1)/(k-3/4)}$. Since the row product exceeds $m$, the remaining factor exceeds $m^{1/(4k-3)}$. Each diagonal $j-i=s$ consists of $k-|s|$ pairs and their distinct primes all divide $\Delta+s$. Similarly $i+j=k+1+s$ gives the same count of distinct primes dividing $H+s$. This proves the assertions for both diagonals.

The polynomial construction develops the fixed-parameter contact and bounded-prime separation arguments in the earlier packets. Here both the constants and the bivariate coefficient budget are controlled while the length grows, and full integer gcds are used at every pair. The location condition (1) is essential to this proof. The prime-support theorem at smaller heights does not cover the entire interval below (1).

* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 12. https://doi.org/10.1215/ijm/1255631807
