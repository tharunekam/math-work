# An effective height bound for prime-power separations

Write \(P_k(n)=\prod_{i=1}^k(n+i)\), \(M(n,k)=\operatorname{lcm}(n+1,\ldots,n+k)\), and \(\lambda_k=\operatorname{lcm}(1,\ldots,k)\). Assume \(m\ge n+k,\ n\ge0,\ k\ge2\), put \(\Delta=m-n,\ H=m+n+k+1\), and write \(b/a=P_k(m)/P_k(n)>1\) in lowest terms. The local prime-power inequalities below hold for the actual product ratio of any such pair. The restriction on the numerator forced by LCM divisibility supplies uniform height bounds for the original question.

**Theorem.** Suppose \(M(m,k)\mid M(n,k)\). If either \(\Delta\) or \(H\) is a prime power, then
\[
                         m<(k+1)\exp(2.07766k).
\]
More precisely, a prime-power \(\Delta\) gives \(m<(k-1)(k+1)^2b^2\), and a prime-power \(H\) gives \(m<2(k-1)b^2\). If \(\Delta\) is prime, \(m<(k+1)^2b^2/(b-a)\). If \(H\) is prime, \(m<2b\). All prime bases and positive exponents are covered. These are height bounds, leaving a finite range for each \(k\) and no automatic exclusion for the other separation types.

## Separation and the periodic defects

At each level \(p^j\), the contribution to the valuation of \(P_k(n)/M(n,k)\) is \(\max(N_j-1,0)\), with \(N_j\) the count of multiples of \(p^j\) in the block. Each count is the floor or ceiling of \(k/p^j\), so two contributions differ by at most one. The difference vanishes if \(p^j\mid k\), \(p^j\mid\Delta\), or \(p^j>k\). Consequently the reduced numerator and denominator of the ratio of the two defects have product dividing
\[
                  Q_\Delta=\frac{\lambda_k}{\operatorname{lcm}(k,\gcd(\lambda_k,\Delta))}.
\]
Under equality of the LCMs this says \(ab\mid Q_\Delta\). Under one-way divisibility, division of the defect ratio by \(M(n,k)/M(m,k)\) can only decrease positive valuation differences, so \(b\mid Q_\Delta\) still. In particular \(b\le\lambda_k/k\). Lengths 1 and 2 are impossible under one-way divisibility.

## The two diagonals

Set \(A_i=n+i\). For \(D=\Delta\) take \(\sigma=1,\ B_i=m+i\), and for \(D=H\) take \(\sigma=-1,\ B_i=m+k+1-i\). In both cases \(B_i=D+\sigma A_i\). Put \(C=|b-\sigma^k a|>0\). For a prime \(p\mid D\) let \(q=p^{v_p(D)},\ c=p^{v_p(C)}\), and let \(u\) be the largest \(p\)-power at most \(k-1\), allowing \(u=1\). Choose \(i\) maximizing \(v_p(A_i)\), and put \(g=\gcd(q,A_i)\).

First, \(q/g\mid C\). If \(g<q\), every \(\sigma+D/A_j\) is congruent to \(\sigma\) modulo \(q/g\) in the ring of rationals with denominator prime to \(p\). The product \(b/a\) is then a \(p\)-adic unit congruent to \(\sigma^k\), so the reduced denominator \(a\) is a unit, proving the assertion. For \(g=q\) it is immediate. In particular \(\Delta\mid(b-a)M(n,k)\) and \(H\mid |b-(-1)^k a|M(n,k)\).

If \(g>u\), all other \(A_j\) have \(v_p(A_j)=v_p(j-i)\le v_p(u)\). Hence
\[
       bA_i/(aB_i)=\prod_{j\ne i}(\sigma+D/A_j)
                  \equiv \sigma^{k-1}\pmod{q/u}.
\]
Since \(g\mid aB_i\), this yields \(qg\mid u Z_i\) for \(Z_i=bA_i-\sigma^{k-1}aB_i\). This integer is positive. When the coefficient of \(B_i\) is positive this is immediate. Otherwise \(b/a>B_i/A_i\) because every other matched ratio exceeds one. Consequently \(q^2\le c qg\le cuZ_i\). If \(g\le u\), then \(q\le cu\) directly and \(q^2\le cuD\).

For \(D=\Delta\) put \(\alpha=(b/a)^{1/k}\). Since all aligned ratios are at most \(1+\Delta/(n+1)\), \(n+1\le\Delta/(\alpha-1)\). Also \(b/a-1=(\alpha-1)(1+\cdots+\alpha^{k-1})<(\alpha-1)kb/a\). It follows that \(m<(k+1)b\Delta/(b-a)\), and \(A_i<kb\Delta/(b-a)+k-1\). Since \(\Delta\ge k\), \(Z_i=(b-a)A_i-a\Delta<(k+1)b\Delta\). For \(D=H\), \(A_i+B_i=H\) gives \(0<Z_i<bH\). We conclude that every full prime power in the respective integer satisfies
\[
 \boxed{q^2<(k+1)b\,u\,p^{v_p(b-a)}\Delta\quad(p\mid\Delta),\qquad
        q^2<b\,u\,p^{v_p(|b-(-1)^ka|)}H\quad(p\mid H).} \tag{1}
\]

## Uniform consequences

For \(q=\Delta\) use \(u\le k-1,\ c\le b-a\) in (1) and the bound on \(m/\Delta\). For \(q=H\) use \(c\le a+b<2b\). These give the stated prime-power bounds. Rosser and Schoenfeld's Theorem 12 gives \(b\le\lambda_k/k<\exp(1.03883k)/k\). Since \((k-1)(k+1)<k^2\), both imply the theorem.

If \(\Delta=p\) is a prime, either \(p\le k\), \(p\mid b-a\), or \(u=c=1\). The first two cases give \(\Delta\le\max(k,b-a)<(k+1)b\); the last gives the same strict bound from (1). If \(H=p\) is a prime then \(p>k\). Either \(p\mid |b-(-1)^ka|\), whence \(p<2b\), or (1) gives \(p<b\).

More generally, if \(D\) is either \(\Delta\) or \(H\) and has a **prime-power divisor** at least \(D^{1/2+\eta}\), for some \(\eta>0\), one-way divisibility implies
\[
           m<(1+1/k)\exp\bigl(1.03883k(1+1/\eta)\bigr).
\]
Indeed (1) gives \(D^{2\eta}<(k+1)(k-1)b(b-a)<k^2b^2<\exp(2.07766k)\) in the difference case. Multiply the resulting bound on \(D\) by \(m/D<(k+1)b/(b-a)\le(1+1/k)\exp(1.03883k)\). In the sum case \(D^{2\eta}<2(k-1)b^2<k^2b^2\) and \(m<D\).

* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 12. https://doi.org/10.1215/ijm/1255631807
