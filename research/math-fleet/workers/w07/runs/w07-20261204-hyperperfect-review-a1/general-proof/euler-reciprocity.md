# A quadratic reciprocity restriction independent of the square cofactor

Let $k>1$ be odd and suppose $n=q^f m^2$ satisfies $k\sigma(n)=(k+1)n+k-1$, with $q$ the Euler prime and $q\nmid m$. Write $S=\sigma(m^2)$ and $T=\sigma(q^f)/2$. Both are odd, $q\equiv f\equiv1\bmod4$, and $q$ is a square modulo $k$. All symbols below are Jacobi symbols of odd positive denominator.

## An identity for every odd index

The equation gives

$$\left(\frac{1-k^2}{S}\right)=\left(\frac{k-1}{q}\right). \tag{1}$$

Indeed $\gcd(n,\sigma(n))=1$, and $S$ is coprime to $k^2-1$. For the latter assertion, $\sigma(n)\equiv2\bmod{k+1}$, and $\sigma(n)\equiv2n\bmod{k-1}$, while $\gcd(n,k-1)=1$. Modulo $q$ the divisor sum $\sigma(q^f)$ is 1, so $(S/q)=(k(k-1)/q)$. Because $q\equiv1\bmod4$ and $q$ is a square modulo $k$, quadratic reciprocity gives $(k/q)=(q/k)=1$. Modulo $S$ the relation is $(k+1)q^f m^2\equiv1-k$. The odd exponent $f$ and invertible square $m^2$ imply $(q/S)=((1-k^2)/S)$. Reciprocity equates $(q/S)$ and $(S/q)$.

Write $k-1=2^u A$ and $k+1=2^v B$ with $A,B$ odd, and put $\epsilon(d)=(d-1)/2$. Formula (1) implies the following criterion whose arguments depend only on $k,q,f$. Set $s_0\equiv Tq^{[v=1]}\bmod8$ and choose its representative in $\{1,3,5,7\}$. Then

$$\left(\frac{T}{AB}\right)
=\left(\frac{2}{q}\right)^u
 \left(\frac{2}{s_0}\right)^{u+v}
 \left(\frac{-1}{s_0}\right)^{1+\epsilon(A)+\epsilon(B)}. \tag{2}$$

To see this, reduce $TS=\sigma(n)/2$ modulo $A$ and $B$. This gives $TS\equiv n\bmod A$ and $TS\equiv1\bmod B$, whence $(S/A)=(q/A)(T/A)$ and $(S/B)=(T/B)$. Expanding the left of (1) into the factors $-1$, $2^{u+v}$, $A$ and $B$, and interchanging the two odd parts with $S$, produces the reciprocity sign $(-1/S)^{\epsilon(A)+\epsilon(B)}$. On the right of (1), $(A/q)=(q/A)$. Cancel the common $(q/A)$.

It remains to replace $S\bmod8$. Put $t=(n-1)/k$, an integer divisible by 4 since $n\equiv1\bmod4$. Since $\sigma(n)/2=1+(k+1)t/2$, this quantity equals 1 modulo 8 when $v\ge2$. If $v=1$, it equals $n\equiv q\bmod8$, since all odd multiples of $t$ coincide modulo 8. Each odd residue is its own inverse modulo 8, giving $S\equiv Tq^{[v=1]}\bmod8$. This proves (2).

## Specialization at index three

For $k=3$, $q\equiv1\bmod12$ and (1) is $(-2/S)=(2/q)$. Also $S\equiv T\bmod8$. If $f=4a+1$, grouping consecutive terms of the geometric sum yields

$$T=\frac{q+1}{2}\sum_{j=0}^{2a}q^{2j}\equiv\frac{q+1}{2}(2a+1)\pmod8.$$

The values of $(-2/d)$ are positive at $d\equiv1,3\bmod8$ and negative at $d\equiv5,7\bmod8$. Evaluating the equality gives

| $f\bmod16$ | Required $q\bmod48$ |
| --- | --- |
| 1 or 5 | 1 or 13 |
| 9 or 13 | 25 or 37 |

These restrictions hold regardless of how many primes divide $m$. For an Euler prime of exponent 1, the residue calculation discards two of the four classes left by $q\equiv1\bmod12$. It does not impose a bound on $m$.

## Prime factors of the Euler divisor sum

A stronger restriction tests individual prime divisors and eliminates the second row of the preceding table. Put $h=(f+1)/2$, an odd integer. The odd integer $T=\sigma(q^f)/2$ factors as

$$T=U_hV_h,\qquad U_d=\frac{q^d-1}{q-1},\qquad V_d=\frac{q^d+1}{2}\quad(d\mid h).$$

Every odd prime $s\mid U_h$ satisfies $((1-k^2)/s)=1$ and every odd prime $s\mid V_h$ satisfies $((k^2-1)/s)=1$. To prove this, each $s\mid T$ is coprime to $q,m,k^2-1$. Since $q^{f+1}\equiv1\bmod s$, multiplication of the defining equation by $q$ gives

$$(k+1)m^2\equiv-(k-1)q\pmod s.$$

Thus $((1-k^2)q/s)=1$. If $s\mid U_h$ then $q^h\equiv1\bmod s$ with $h$ odd, so $q$ is a square modulo $s$. If $s\mid V_h$, then $(-q)^h\equiv1\bmod s$ and $-q$ is a square. Substitution proves both claims. In particular every odd prime factor of $q+1$ must split $k^2-1$ in this sense, because $V_1\mid V_h$.

At $k=3$ these conditions say that every prime factor of $U_h$ is 1 or 3 modulo 8, and every prime factor of $V_h$ is 1 or 7 modulo 8. Each pair of residues is closed under multiplication. Since $V_1=(q+1)/2$ divides $V_h$, it is 1 or 7 modulo 8. Thus $q\equiv1$ or $13\bmod16$, and $q\equiv1\bmod3$ yields $q\equiv1$ or $13\bmod48$ for all exponents. More precisely,

| Euler prime at $k=3$ | Every prime divisor of $h=(f+1)/2$ | Possible $f\bmod16$ |
| --- | --- | --- |
| $q\equiv1\bmod48$ | 1 or 3 modulo 8 | 1 or 5 |
| $q\equiv13\bmod48$ | 1 modulo 8 | 1 |

For any $d\mid h$ one has $U_d\mid U_h$, $V_d\mid V_h$, since $h/d$ is odd. Consequently $U_d\equiv1,3\bmod8$. If $q\equiv1\bmod8$, the geometric sum gives $U_d\equiv d\bmod8$. If $q\equiv5\bmod8$, it gives $U_d\equiv3d-2\bmod8$, so $d\equiv1,7\bmod8$. The quotient $V_d/V_1$ also divides $V_h$, hence is 1 or 7 modulo 8. For $q\equiv5\bmod8$ its alternating geometric sum gives $V_d/V_1\equiv1+4(d-1)/2\bmod8$, forcing $d\equiv1\bmod4$. Together the two tests force $d\equiv1\bmod8$. Apply the argument to every prime divisor $d$ of $h$, then multiply their residues to obtain the table. In particular no $k=3$ solution can have Euler exponent $f\equiv9$ or $13\bmod16$, regardless of support size.

The exclusion has a concrete limit. At $k=3,q=577,f=5$, the necessary prime-factor tests all pass. For $h=3$ one gets $U_h=333507=3\cdot19\cdot5851$ and $V_h=96050017=7\cdot17^2\cdot79\cdot601$. The listed primes lie in the required residue classes. These numbers give a permissible Euler prime and exponent for this local test alone. They provide no square cofactor satisfying the original equation.
