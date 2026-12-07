# An independent divisor certificate for the known defect-one exclusion

Let \(M=p^a r^b\) for odd primes \(p<r\) and positive even integers \(a,b\). For every odd \(k>1\), the equation \(M-k(\sigma(M)-M)=1\) is impossible. The accompanying [variable-defect analysis](three-prime-defect-growth.md) proves this using a quadratic gap and treats other positive defects. This note records a second elementary proof using two integer divisibilities. The result itself already appears in the prior report discussed below.

The exponent reduction in the accompanying analysis applies since \(D=1\le kr\). It gives \(p\ge5,\ a=b=2,\ r\le p(p-2)\), and \(d=(k+1)(p+r-1)-pr>0\).

## First divisor

Write \(u=p+r,\ v=pr,\ z=r/p\), and \(T=\sigma(M)-M=v(u-1)+u^2+u+1\). The identities \(kT=v^2-1\) and \(d=(k+1)(u-1)-v\) give

\[
 dT=u(u^2-3v-1),\qquad 0<d<z.
\]

Here \(T>uv\) and \((u^2-3v)/v=z+1/z-1<z\). Rearranging yields \(Lv=P(u)\), where

\[
 L=(d+3)u-d,\qquad P(u)=u^3-du^2-(d+1)u-d.
\]

Modulo \(L\) we have \((d+3)u\equiv d\). Thus \(L\) divides the positive integer

\[
 R=-(d+3)^3P(d/(d+3))=3d(d+2)(d^2+4d+6).
\]

## Second divisor

Let \(x=p+1,\ y=r+1,\ h=p-k-1\ge1\). From \(d=p(p-1)-h(u-1)\) one gets \(h<p/z\). Because \(p^2-k(p+1)=hx+1\), the equation for \(M\) is

\[
 (hx+1)(y-1)^2=k(x^2-x+1)y+1.
\]

Reduction modulo \(y\) shows that \(t=hx/y\) is a positive integer. Substituting \(hx=ty\), expanding and canceling \(y\) gives \(ty^2+(1-2t)y+t-2=k(x^2-x+1)\). Multiply by \(t\) and reduce modulo \(x\). Using \(ty=hx\) and \(k=x-h-2\), one obtains \(x\mid t(h+t)\). Consequently

\[
 p+1\le t(h+t),\qquad t<(p+1)/z^2.
\]

## Finite residue calculation

If \(d\ge9\), then \(u>(d+1)p\). The upper bound \(L\le R\) implies

\[
 p+1<\frac{R+d}{(d+3)(d+1)}+1<4d^2.
\]

For the last inequality, the difference \((4d^2-1)(d+3)(d+1)-(R+d)\) is \(j^4+34j^3+401j^2+1831j+2220>0\) for \(j=d-9\). Now \(t<(p+1)/z^2<4\), and \(p+1\le t(h+t)<3p/d+9\le p/3+9\). Hence \(p<12\). This contradicts \(9\le d<z\le p-2\le9\).

The integer \(d\) is odd. For each remaining \(d=1,3,5,7\), the table gives every even \(u\ge12\) such that \(L=(d+3)u-d\mid R\). These restrictions on \(u\) follow since \(p,r\) are distinct odd primes with \(p\ge5\).

| \(d\) | \(R\) factored | Candidate \(u\) | Test from \(v=P(u)/L\) |
|---|---|---|---|
| 1 | \(3^2\cdot11\) | none | |
| 3 | \(3^5\cdot5\) | 14, 68 | division gives remainders 72, 180, respectively |
| 5 | \(3^2\cdot5\cdot7\cdot17\) | 40, 670 | \(u^2-4v=892,225920\), respectively |
| 7 | \(3^3\cdot7\cdot83\) | none | |

The two discriminants lie strictly between \(29^2,30^2\) and \(475^2,476^2\), respectively. Neither equals \((r-p)^2\). This completes the second proof.

## Prior work

Te Riele defines the auxiliary equation in equation (3). His Rule 1 adjoins \(q=(k+1)M-k\) when that number is prime. [Rules for constructing hyperperfect numbers](https://www.fq.math.ca/Scanned/22-1/teriele.pdf)

For \(k=2^t-1\), \(D=1\) says \(2^{t-1}M\) is almost perfect. The recent report summarized in §4.1 of the author's overview also states the whole two-prime exclusion for arbitrary even levels \(k+1\), including arbitrary exponents. The divisor certificate above therefore carries no claim of novelty for its conclusion. [Author's overview](https://www.academia.edu/179631267/On_the_Almost_Perfect_Number_Conjecture_Overview_of_the_Project) · [Antalan and Dris on even almost perfect numbers](https://arxiv.org/abs/1602.04248)
