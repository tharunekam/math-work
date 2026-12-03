# Pair coefficients when the Euler exponent is five

Suppose \(k\ge3\) is odd and \(n=p^ar^bq^5\) solves \(k\sigma(n)=(k+1)n+k-1\), with ordinary primes \(p<r\), even \(a,b\ge2\), and Euler prime \(q\). Write \(N=k+1\) and \(d_{xy}=N(x+y-1)-xy\).

**Theorem.** The ordinary pair always has \(d_{pr}<0\). The only possible positive coefficient among all three pairs is \(d_{pq}\), and this requires \(a=b=2\) and \(p<q<r\). The theorem is uniform in the primes and \(k\). It does not exclude the remaining sign case or prove existence there.

## Growth of the omitted prime

Let \(x<y\) be a pair with exponents \(c,f\), and let \(z\) have exponent \(t\). For \(M=x^cy^f,\ S=\sigma(M),\ D=NM-kS\), the component equation gives

\[
 D z^t=k S(1+z+\cdots+z^{t-1})-(k-1)>kS z^{t-1}.
\]

Thus \(D>0\) and \(z>kS/D\). The exact geometric identity

\[
 D(x-1)(y-1)=k(x^{c+1}+y^{f+1}-1)-d_{xy} M
\]

shows that if \(d_{xy}>0\), then

\[
   z>\frac{(1-1/x)(1-1/y)}
                   {x^{-(c+1)}+y^{-(f+1)}}.              \tag{1}
\]

The same hypothesis implies \(y\le x(x-2)\). Indeed \((x-N)y<N(x-1)\), with \(x-N\ge1,\ N\le x-1\), hence \(y<(x-1)^2\). The earlier [two-prime defect proof](../mccranie-next/three-prime-defect-growth.md) implies \(c=2\) whenever \(c,f\ge2\). Explicitly if \(c\ge3\), then \(d_{xy}< (x-2)(x/y^2+y/x^3)<1\); evaluate the convex function at \(y=x\) and \(y=x(x-2)\).

## A bound from an exact ordinary square

Whenever one ordinary slot has exponent 2 and base \(x\), and another prime \(z\ge13\) has exponent \(t\), the [saturated-profile argument](../mccranie-euler-exponent/profile-bound.md) gives

\[
                      z^{t-1}<84k^2x^4.                  \tag{2}
\]

For completeness distinguish \(z\) as saturated, put \(\Lambda=3k(z-1)\), and initialize \(x^2\) exact with the third slot omitted. The stopping threshold is \(z^t\le28kB\) for current denominator \(B\). If the process advances to a saturated third prime \(y\), then \(y-1\le\Lambda x^2\). On advancing it to exact we have \(y^f\le\Lambda x^2\), and the exact component bound \(z^t<2N x^2y^f\) applies. In all cases \(z^t\le28k\Lambda x^4<84k^2 z x^4\). For an ordinary distinguished prime, an exact Euler slot has numerator of 2-adic valuation one at most, and the saturated distinguished denominator is even. This preserves separation from \(N/k\) as in the [ordinary-profile proof](../mccranie-euler-exponent/ordinary-exponents-all-e.md).

## Applying the bounds

If \(d_{pr}>0\), the smaller ordinary exponent is \(a=2\). Equation (1) gives \(q>(8/25)p^3\), using \(r>p\ge5,\ b\ge2\). But the [Euler congruence](necessary-conditions.md) gives \(q\ge13\), so (2) yields \(q^4<84 k^2p^4<84p^6\). This is impossible because \((8/25)^4 5^6>84\).

If a pair involving \(q\) has positive coefficient, its smaller prime must be an ordinary prime \(x\) of exponent 2, and the larger prime is \(q\). The omitted prime \(z\) satisfies

\[
  z>\frac{(1-1/x)(1-1/q)}{1+x^3/q^6}\,x^3
    >\frac7{10}x^3 .
\]

Here \(x\ge5,\ q\ge13,\ x^3/q^6<1/125\). In particular \(z>x^2>q\), so \(x=p,\ z=r\) and \(q\) is the middle prime. If \(b\ge4\), (2) implies \(r^3<84k^2p^4\), contrary to \(r>(7/10)p^3\) for \(p\ge7\), since \((7/10)^3 7^3>84\). If \(p=5\) then \(k=3\), and \((7/10)^3 5^5>84\cdot3^2\) gives the same contradiction. Hence \(b=2\).

Each \(d_{xy}\) is odd and therefore nonzero. This proves the stated signs.
