# A minimum-weight bound indexed by the reduced denominator of the leading-power exponent

Let \(W_1(S)=W_3(T)\) for finite sets of positive exponents, of odd cardinalities \(c,n\). Put \(p=\min(c,n+2)\) and \(g=|c-n-2|>0\); the two terminal factorial orders are \(p,q=p+g\). The two supports have the same least exponent \(R\), so \(M=2^R\) is their common least weight. Write \(P=\prod_{i=1}^g(p+i)\), and normalize each moment by its leading monomial to obtain \(A_p,A_q\). Equality gives \(K A_p=P A_q\), for an integral power \(K=2^J\). The known bounds are \(P/2<K<2P\) and
\[
                    pM\,|K-P|<2\max(K,P).
\]
Here \(J\ge1\): \(P\ge6\). The even gap \(g\), the orientation of the two sides and the exponent \(J\) can all vary. [Normalized moment and leading bounds](CommonCompletion.md)

**Theorem.** For each fixed even \(g\ge2\) there is an effective \(C_g\) such that every equality satisfies
\[
                2^R\ \le C_g\,p^{\,g/\gcd(g,J)-1}.
\]
There is no height bound or adjacency assumption. For instance, at gap six the exponents in this bound are \(1\) when \(3\mid J,\ 2\nmid J\), and \(2\) when \(2\mid J,\ 3\nmid J\), compared with \(5\) when \(\gcd(g,J)=1\). The known floor theorem already excludes \(g\mid J\) for all sufficiently large \(p\). [Floor theorem](../mask-distribution/SparseCardinalities.md)

## Polynomial part of a root

Write \(b=\gcd(g,J)\), \(k=g/b\), and \(F(x)=\prod_{i=1}^g(x+i)\). For \(b>1\), let \(Q(x)\) be the polynomial part of the monic Laurent expansion \(F(x)^{1/b}\) at infinity. It has degree \(k\) and rational coefficients. Choose a positive integer \(d\) clearing these denominators. By construction, \(\deg(F-Q^b)\le g-k-1\). Let \(B\) be the sum of absolute coefficients of this remainder. For \(p\ge1\) above an effective bound ensuring \(Q(p)>0\), factor the difference of the two \(b\)-th powers to get
\[
 |F(p)^{1/b}-Q(p)|\le
       \frac{B p^{g-k-1}}{F(p)^{(b-1)/b}}\le B/p .
\]
All the polynomial computations use rational arithmetic.

For \(k\ge2\), \(Q\) has at least two distinct complex roots. Center the variable at \(y=x+(g+1)/2\), and set \(\delta_i=i-(g+1)/2\). Because \(\sum\delta_i=0\), the coefficients of \(y^{k-1}\) and \(y^{k-2}\) in \(Q\) are respectively zero and \(-\sum_i\delta_i^2/(2b)\ne0\). A monic \(k\)-th power of one linear factor with its next coefficient zero would be exactly \(y^k\).

By Shorey and Tijdeman's Theorem 1 with averaging length one, the largest prime factor of \(dQ(p)\) eventually exceeds every prime factor of \(2d\), with an effective threshold depending only on this integer polynomial. Thus \(Q(p)\ne 2^{J/b}\) above that threshold. If \(k=1\) then \(Q(p)=p+(g+1)/2\) is already a half-integer. In either case \(|Q(p)-2^{J/b}|\ge1/d\) for sufficiently large \(p\). [T. N. Shorey and R. Tijdeman, *On the greatest prime factors of polynomials at integer points*, Theorem 1, p. 188](https://www.numdam.org/article/CM_1976__33_2_187_0.pdf)

For such \(p\) with \(p\ge2dB\), the difference between the positive \(b\)-th roots of \(P\) and \(K\) is at least \(1/(2d)\). Consequently
\[
 |P-K|\ge\frac{\max(P,K)^{(b-1)/b}}{2d},\qquad
        M<\frac{4d\,\max(P,K)^{1/b}}{p}
           \le \frac{8d(p+g)^k}{p}.
\]
There are finitely many divisors \(b\) for fixed \(g\). In the remaining bounded range, \(P\) contains an odd factor greater than one, since its consecutive factors start at \(p+1\ge2\) and \(g\ge2\). Hence \(|P-K|\ge1\), and \(pM<4P\) absorbs these cases in an effective \(C_g\). The same last argument handles \(b=1\) everywhere.

## Explicit square-root cases

When \(J\) is even one may take \(b=2,\ k=g/2\), regardless of whether a larger common divisor is available. In the following two infinite subfamilies the separation of \(Q(p)\) from powers of two is elementary and uniform in the integer \(p\).

For odd \(k\), \(Q(p)\) has exact reduced denominator \(2^{k+\nu_2(k!)}\). Indeed, in \(\sqrt{\prod_{i=1}^{2k}(1+iz)}\), the coefficient of \(z^j\) has unique smallest two-adic valuation coming from \(\binom{1/2}{j}[k(2k+1)]^j\). The factor in brackets is odd. The valuation of \(\binom{1/2}{j}\) is \(-j-\nu_2(j!)\), strictly decreasing with \(j\); every remaining contribution uses an integer multiplier and an earlier binomial coefficient. In the degree-\(k\) polynomial \(Q(p)\), the constant term therefore has strictly smaller valuation than all higher powers evaluated at any integer \(p\).

For \(k=2l\) with \(l\) odd, split the \(4l\) factors into \(l\) successive quartets. Their products are \(Y_i^2-1\), with \(Y_i=(x+4i)^2+5(x+4i)+5\), \(0\le i<l\). Let \(A=\prod_iY_i,\ U=1-\prod_i(1-Y_i^{-2})\). At infinity \(U\) starts in degree \(-4\). The polynomial part of \(A\sqrt{1-U}\) retains only the binomial terms \(0\le j\le s=(l-1)/2\). Each polynomial part of \(AU^j\) has integer coefficients since every \(Y_i\) is monic. Modulo two all \(Y_i\) equal \(y=x^2+x+1\), while \(U=y^{-2}+O(y^{-4})\) because \(l\) is odd. The polynomial part of \(AU^s\) reduces to \(y^{l-2s}=y\), hence evaluates to an odd integer for every integer \(x\). Once again its binomial coefficient has uniquely smallest valuation. For \(s>0\) the exact denominator is \(2^{s+\nu_2(s!)}=2^{\nu_2(l!)}\). At \(s=0\), \(Q=Y_0\) is itself odd, distinct from any positive even power of two. The displayed \(B/p\) bound now makes the root separation explicit without a greatest-prime-factor cutoff. The cases \(k\) odd and \(k=2\bmod4\) cover three of the four residue classes of \(k\).

## The quadratic phase and the special quartic product

There is a separate quantitative bound in the phase \(J=gm+g/2\). Let \(D=r-s\), the reciprocal weight sum on the shorter terminal side minus that on the longer one. For \(p\ge g\) and every integer \(h\ge0\),
\[
 p\,\operatorname{dist}(D/g,2^{-h}\mathbb Z)>
      \frac{2^{(2m-18h-432)/10}}{24}-(g^2+9).
\]
Here all constants are uniform in \(g\). Write \(\mu=p+(g+1)/2,\ G=P^{1/g}\), and let \(H\) be the harmonic mean of \(p+1,\ldots,p+g\). Then
\[
 0\le\mu-G\le\mu-H=
 \frac{\sum_i(p+i-\mu)^2/(p+i)}{\mu\sum_i1/(p+i)}
 \le(g^2-1)/(12p).
\]
For terminal order \(v\) and reciprocal sum \(t\), write \(A_v=1+x\). The normalized elementary-symmetric expansion gives \(0\le x-t/v\le1/[v(v-1)],\ x\le1/(v-1)\). From \(0\le x-\log(1+x)\le x^2/2\) one obtains \(|\log A_v-t/v|\le2/v^2\). Put \(u=\log(A_q/A_p)/g\). Thus \(|g u+D/p|\le(g+4)/p^2\), and \(|u|\le1/[g(p-1)]\le1/2\). Since \(G\le2p,\ G-p\le g,\ |D|\le1/2\),
\[
 |Gu+D/g|\le 1/(2p)+2(g+4)/(gp)\le13/(2p),\qquad
 G|e^u-1-u|\le G u^2\le8/(g^2p)\le2/p.
\]
This yields \(\big|K^{1/g}-(\mu-D/g)\big|\le(g^2/12+9)/p\). Take \(d_0\) nearest to \(D/g\) in \(2^{-h}\mathbb Z\), resolving ties toward zero. Then \(|d_0|\le1/4,\ X=2^{h+1}(\mu-d_0)\) is integral, and the quadratic phase gives \(K^{1/g}=2^m\sqrt2\). Since \(\mu-d_0+G e^u<6p\),
\[
 0<|X^2-2^{2m+2h+3}|
 \le 24\cdot4^h\bigl(p|D/g-d_0|+g^2+9\bigr).
\]
Beukers's bound \(N<435+10\log_2|L|\) for \(X^2-L=2^N,\ L\ne0\) proves the claim. [F. Beukers, *On the generalized Ramanujan–Nagell equation I*, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf) · [Precision 2048 at gap two](ReciprocalDiscrepancy2048.md)

At \(g=4\), \(P=Y^2-1\), where \(Y=p^2+5p+5\) is odd. For even \(J\) the closest possible even squares on either side are \((Y-1)^2,(Y+1)^2\); each has relative distance \(2/(Y+1)\) from \(P\), with denominator the larger of the two numbers being compared. Hence \(pM<Y+1\) by the normalized bound. This gives \(M\le p+5\) if \(p\ge7\). For every \(J\), \(Y^2-K\ne0\) by parity and
\[
  2^{(J-435)/10}<1+\frac{2\max(P,K)}{pM}.
\]
When \(p\ge2^{112}\), \(P/2<K<2P,\ P<2p^4\), and the left side is greater than \(2^{-43.6}p^{2/5}>2\). It follows that \(R<48+(13/5)\log_2p\).

The companion exact tests raise rational endpoints to integer powers, verify polynomial-part recurrences, and check the stated square-root denominators. The largest-prime-factor theorem is used in the general all-gap argument; its effective threshold is not evaluated numerically here. The registered adjacent-support statement remains open. [Verification source](verify-terminal-root-bounds.cjs) · [Replay output](terminal-root-bounds.json)
