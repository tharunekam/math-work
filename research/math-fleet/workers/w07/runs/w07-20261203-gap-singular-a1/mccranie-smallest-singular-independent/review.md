# Independent review of the smallest-order singular-root exclusion

**Verdict.** I approve the written theorem for odd \(k\ge3\), primes \(q<p<r\), and \(n=q^9p^4r^2\) satisfying \(k\sigma(n)=(k+1)n+k-1\). Every such solution satisfies \(q\nmid 2r+1\). The argument covers both size alternatives and has no upper bound on the pair remainder \(\ell\). This proof review applies to manuscript SHA-256 129d4af2561c8e858fed04942e3ec77ce505696d46ccd3b87ff35f810f1be280. [Frozen manuscript](../mccranie-euclidean-independent/smallest-singular-exclusion.md)

**Prerequisites and parity.** The size reduction gives \(q\ge1024\) and exhaustive alternatives \(r>q^2\) or \(r^2<3q^2p\). The second alternative also gives \(p^5>q^6/3\) and \(r<q^2\). I read the earlier independent review of the finite exclusion below 1024, including its parameter coverage and rerun. This review relies on that recorded finite result. The identity \(n-1=k(\sigma(n)-n-1)\) and the proper divisor \(n/q>1\) give \(k<q\). Thus all three primes are odd, \(p\ge q+2\), \(N=k+1\) is even, \(h=q-N\) is odd and \(A=N(q-1)\) is even. Both positive remainders \(\ell=hp-A\) and \(d=A(p-1)-\ell r\) are odd. [Size reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md) · [Earlier independent review and finite check](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-smallest-four-two-independent/review.md)

**Congruences.** Expansion of the definitions gives the integer identity
\[
d+\ell(r-1)=A(p-1)-\ell=kpq.
\]
For \(J=(r+1)d-\ell\) it also gives \((r-1)J-r^2d=-kpq\). Suppose \(q\mid 2r+1\). Doubling the first identity forces \(q\mid 2d-3\ell\). Multiplying the second by four gives \(q\mid d+6J\), because \(4r^2\equiv1\) and \(4(r-1)\equiv-6\pmod q\). Neither congruence divides by a potentially nonunit.

**Large \(r\).** The Euclidean-chain estimate gives \(2h<q-1\) and \(\ell d<h^2/p+1/20\). Hence
\[
q/4-h^2/p>\frac{q(q+2)-(q-1)^2}{4(q+2)}
=\frac{4q-1}{4(q+2)}>\frac1{20}.
\]
The last inequality is equivalent to \(76q>28\). Positivity now gives \(\ell,d\le\ell d<q/4\). The integer \(2d-3\ell\) is odd, hence nonzero, and is strictly between \(-3q/4\) and \(q/2\). This contradicts divisibility by \(q\). [Large-\(r\) estimates](https://github.com/tharunekam/math-work/blob/125bb2765471b05053d04db3cd18065f3c9a8e88/research/math-fleet/workers/w07/runs/w07-20261203-euclidean-finiteness-a1/mccranie-residual-review-20261203/smallest-large-euclidean-chain.md)

**Small \(r\).** The coupled-remainder result supplies \(d,J\ge1\) and \(dJ<B^2/p^3+1/4\), where \(B=kq<q^2\). As \(p^5>q^6/3\),
\[
B^2/p^3<3^{3/5}q^{2/5}<q/32 .
\]
For the second inequality \(3^{3/5}<2\) follows from \(27<32\), while \(q^{3/5}\ge1024^{3/5}=64\). Therefore \(0<d+6J\le7dJ<7q/32+7/4<q\). The final strict inequality needs only \(25q>56\). This contradicts the second congruence. [Small-\(r\) identity and strict bound](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/smallest-coupled-remainders.md)

**Interpretation.** Put \(W=k(1+p+\cdots+p^4)(r^2+r+1)\) and \(M=p^4r^2\). Multiplying the original equality by \(q-1\) gives \([qW-N(q-1)M]q^9=W+(k-1)(q-1)\). If \(q\mid k(1+p+\cdots+p^4)\), reduction modulo \(q\) would give \(q\mid k-1\), contrary to \(1<k<q\). The quadratic derivative \(k(1+p+\cdots+p^4)(2r+1)\) is consequently nonzero modulo \(q\) at every root realized by a solution. The full equation can still have a simple modular root. This is a written necessary condition. No Lean verification of this theorem or closure of McCranie’s original conjecture is claimed.
