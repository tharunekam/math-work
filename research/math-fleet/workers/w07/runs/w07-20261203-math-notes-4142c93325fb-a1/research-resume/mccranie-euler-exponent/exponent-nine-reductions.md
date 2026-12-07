# Prime order and all pair gaps for Euler exponent nine

Suppose \(n=p^a r^b q^9\) satisfies the odd-\(k\) hyperperfect equation, with ordinary primes \(p<r\). Put \(N=k+1,\ M=p^a r^b\). The [exponent bound](exclude-thirteen.md) gives \(a,b\in\{2,4,\ldots,16\}\).

**Theorem.** Such a solution must satisfy \(q<r\). If an ordinary prime is smaller than \(q\), its exponent is at least 4. Moreover

\[
  N(x+y-1)<xy
\]

for each of the three pairs of distinct primes \(x,y\) in \(n\). Equivalently \((x-N)(y-N)>N(N-1)\) for every pair. In particular, none of the positive-\(d\) quadratic families in the previous audit remains for exponent nine.

Use the [Euler profile alternative](profile-bound.md) with \(\Lambda=3k(q-1)\), \(K=28\) for \(q\ge13\) and \(K=96\) for \(q=5\). The alternative holds at every profile, so ordinary slots can be initialized as saturated or exact at any known prime.

## The largest prime cannot be the Euler prime

Suppose \(p,r<q\), and initialize both ordinary slots saturated. The stopping alternative is impossible since \(Kk(p-1)(r-1)<Kq^3<q^9\). Suppose \(s^c\) is the first power made exact and let \(t\) be the other prime. Then \(s^c\le\Lambda(t-1)<3kq^2\). The next stopping bound would be \(q^9\le Kk s^c(t-1)<3Kq^5\), impossible since \(q^4>3K\). Therefore \(t^f\le\Lambda s^c\) and \(M\le\Lambda(s^c)^2<27k^3q^5\). Since \(q^9<2NM\), this gives \(q^4<54Nk^3\le72k^4\).

On the other hand, \(n/p,n/r,n/q\) are three distinct nontrivial proper divisors, so

\[
 k(1/p+1/r+1/q)\le (n-1)/n<1.
\]

Thus \(q>3k\), a contradiction.

## Small ordinary primes cannot have exponent 2

For either ordinary prime \(s\) of exponent \(c\), initialize \(s^c\) exact and the other slot \(t\) omitted. If the process stops immediately then \(q^9\le Kk s^c\). Otherwise \(t-1\le\Lambda s^c\). If the next step stops then \(q^9\le Kk s^c(t-1)\le Kk\Lambda s^{2c}\). If it advances, \(t^f\le\Lambda s^c\), whence \(q^9<2NM\le2N\Lambda s^{2c}<Kk\Lambda s^{2c}\). In every case

\[
               q^8<3K k^2 s^{2c}. \tag{1}
\]

For \(q\ge13,\ s<q,\ c=2\), this would give \(q^2<84\), impossible. When \(q=5\) and \(k=3\), no ordinary prime is smaller than \(q\).

## Excluding each positive pair gap

For any pair \(x<y\) with exponents \(c,f\) and cofactor \(m=x^c y^f\), the defect \(D'=Nm-k\sigma(m)\) is positive by isolating the third prime power in the original equation. Let \(d_{xy}=N(x+y-1)-xy\). The identity

\[
 d_{xy}m=k(x^{c+1}+y^{f+1}-1)-D'(x-1)(y-1)
\]

shows, by the same convexity estimate as in the [two-prime cofactor reduction](../mccranie-next/three-prime-defect-growth.md), that \(d_{xy}>0,\ c\ge3,\ f\ge2\) are incompatible. Explicitly \(d_{xy}>0\) implies \(y\le x(x-2)\), whereas \(0<d_{xy}<(x-2)(x/y^2+y/x^3)<1\) if \(c\ge3,\ f\ge2\); convexity gives the strict upper bound from the two endpoints. Thus every positive pair gap requires the smaller prime to have exponent 2. If the pair contains \(q\), this contradicts either its exponent 9 or (1).

For the ordinary pair, suppose \(d_{pr}>0\). Then \(a=2,\ p<2N,\ r<Np\). Initialize \(p^2\) exact and \(r\) saturated. For \(q\ge13\) the stopping alternative is impossible since \(Kk p^2(r-1)<224 q^5<q^9\). Hence \(r^b\le\Lambda p^2\). But \(q^9<2NM\le2N\Lambda p^4<96q^7\), impossible for \(q\ge13\). If \(q=5\), then \(k=3,\ p=7\) from \(p<8,\ p\ne q\). The positivity bound \(r(p-N)<N(p-1)\) would give \(r<8\), again impossible. Thus \(d_{pr}\) cannot be positive. Each \(d_{xy}\) is odd, so every pair gap is strictly negative.

This leaves only \(p<q<r\) or \(q<p<r\), with all three pair gaps negative and with the individual ordinary powers restricted by (1). The unrestricted existence question in this region is unresolved.
