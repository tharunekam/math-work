# Uniform restrictions with a variable gap

Let \(p<r\) be the ordinary odd primes, \(k\ge3\) odd, \(M=p^2r^2\), and \(S=(p^2+p+1)(r^2+r+1)\). Use the positive odd \(d,j\) of the [fixed-gap proof](../mccranie-next/fixed-j-finiteness.md). Here \(d=(k+1)w-pr\), \(w=p+r-1\), and \(j=w-(k+2)d-3k\). The prior exclusion allows \(j\ge3\). This audit concentrates on Euler exponent one and uses the necessary conditions
\[
 D=(k+1)M-kS=\alpha k+\beta^2,\qquad
 D(q+1)=P=(k+1)M-k+1,\qquad
 \alpha=j(d+3)-3,\quad\beta=d+j.
\]
An absolute upper bound on \(j\) and a contradiction for every \(j\) remain open.

## Primality enforces a larger defect

Every prime divisor of \(n=Mq^e\) exceeds \(k\), so \(p,r,q\) are units modulo 3. If either \(p\) or \(r\) is 1 modulo 3, then \(3\mid S\). The hyperperfect equation \(k\sigma(n)=(k+1)n+k-1\) excludes \(k\equiv1,2\bmod3\), since its left side vanishes and its right side would respectively be \(2n\) or \(1\). Hence \(3\mid k\). In this case \(d\equiv-(p-1)(r-1)=0\) and \(j\equiv w\equiv pr\ne0\bmod3\).

In the remaining case \(p,r\equiv-1\bmod3\), one has \(w\equiv0\), \(d\equiv2\), and \(j\equiv k+2\bmod3\). Thus \(d\not\equiv1\bmod3\) universally. If \(3\mid j\), this second case applies and \(k\equiv1\bmod3\). Writing \(p=3x-1,r=3y-1\) gives
\[
 d+1=3[(k+2)(x+y)-(k+1)-3xy],
\]
so \(d\equiv2\bmod9\). Consequently \(d\ge3\), and \(d\ge11\) when \(j=3\). In this reduced branch, \(D\ge27k+64\). For \(j\ge5\) the formula gives this bound at \(d=3,j=5\). For \(j=3\) the stronger floor \(d\ge11\) suffices. This particular congruence argument uses the square exponents on the ordinary primes and applies to every admissible Euler exponent.

## Terminal cases and stage bounds

In the Vieta descent let \(h>0\) be the surviving coordinate and \(k_0=-s\) the first nonpositive one. The terminal equation gives
\[
 j=h+(d+1)s-2d+1+\frac{s(s-1)-d}{h}.
\]
For \(s=0\), integrality forces \(h\mid d\), so \(j=h+1-2d-d/h<0\). For \(s=1\), \(d=h(h+2-j)/(h+1)>0\) gives \(j\le h+1\), while \(h+1\mid j-1\) excludes \(j>1\). Thus every remaining seed has \(s\ge2\).

Put \(a=d+1\). The successive positive stages with \(k_i>h_i\) obey
\[
 k_1=ah+s-1,\qquad k_{i+1}=(a^2-2)k_i-k_{i-1}+a(2d+j-1)-2.
\]
This follows by eliminating \(h_i\) from the two Vieta root changes. Since \(k_i>k_{i-1}\) and \(a(2d+j-1)>2\), every stage from the second on has
\[
 D_i > L_i:=\alpha(d+2)(d^2+2d-2)^{i-1}.
\]
All admissible \(D_i\) divide the nonzero integer \(H=H_j(d)=\alpha^5 P(-\beta^2/\alpha)\) from the fixed-gap proof, where \(P(X)=(X+1)V(X)^2-X+1\), \(V=(d+3)X^2+(3d+3+j)X+\beta\). In particular
\[
 W=(d+3)\beta^4-(3d+3+j)\beta^2\alpha+\beta\alpha^2,\qquad
 H=(\alpha-\beta^2)W^2+(\alpha+\beta^2)\alpha^4.
\]

Two exact polynomial comparisons bound the number of stages on unbounded regions of the \((d,j)\) plane.

| Region | Substitution for the polynomial test | Positive polynomials | Result |
|---|---|---|---|
| \(3\le j\le d\) | \(j=3+y,\ d=j+x\) | \(L_6-H,\ L_6+H\) | At most five stages |
| \(3\le j\le d^2\) | \(d=3+x,\ j=(3+d^2y)/(1+y)\) | \((1+y)^{10}(L_7-H),\ (1+y)^{10}(L_7+H)\) | At most six stages |

The substitutions use real \(x,y\ge0\). In the first row the two polynomials each have 104 nonzero monomials, all positive. In the second they each have 185, all positive. Their coefficient of \(x^0y^{10}\) is positive, which gives strict positivity also at \(j=d^2\) by taking \(y\to\infty\). Thus the bounds apply for every admissible \(d,j\) in the specified regions. In particular, a solution at stage seven or later must satisfy \(j>d^2\).

## The entire \(s=2\) family

Write \(t=h,\ u=(d-2)/t\). Since \(d\ge3\), this gives positive integers with
\[
 d=tu+2,\qquad j=t-u+3,\qquad t\ge u\ge1.
\]
Both are odd because \(d\) is odd. Since \(d-j=(t+1)(u-1)\ge0\), the five-stage bound applies. Here \(k_0=-2\) and \(k_1=at+1\). At odd \(d,j\) the scalar recurrence gives \(k_{i+1}\equiv k_{i-1}\bmod2\), leaving stages 1, 3 and 5.

If \(tu\equiv2\bmod3\), then \(d\equiv1\), already impossible. If \(tu\equiv1\bmod3\), then \(t\equiv u\), \(3\mid j\), and \(3\mid d\), also impossible. Thus \(3\mid tu\) and \(d\equiv2\bmod3\). Modulo 3 the recurrence is \(k_{i+1}\equiv k_i-k_{i-1}+1\), with \(k_0\equiv k_1\equiv1\). Consequently all stages have \(k_i\equiv1\), so \(3\mid j\). The relations \(3\mid tu\) and \(t\equiv u\bmod3\) force both \(t\) and \(u\) to be odd multiples of 3.

**For each fixed \(u\), this family has effectively finitely many candidates even when \(d,j\) both vary.** Treat \(t\) as the variable. At a retained stage \(i\), \(k_i(t)\) has degree \(2i\) and leading coefficient \(u^{2i-1}\). The degree of \(D_i(t)\) is \(2i+2\), with leading coefficient \(u^{2i}\). These follow from the recurrence and \(d=tu+2\). For \(u\ge5\) put \(t_0=(u-5)/(u+1)\), giving \(\beta(t_0)=0\), \(d(t_0)\ge2\), and \(j(t_0)=-d(t_0)\). Then \(\alpha(t_0)=-(d^2+3d+3)<0\). At \(t_0\), \(k_1\ge1\), \(k_0=-2\), and the scalar recurrence has positive constant \(d^2-3\) and multiplier \((d+1)^2-2\ge7\). Induction gives positive \(k_i\), so \(D_i(t_0)<0\). The positive leading term of \(D_i\) gives a real zero.

At a real zero of \(D_i\), the corresponding \(P_i=(k_i+1)M-k_i+1\) is nonzero. Indeed the conic identities construct real \(p,r\), and
\[
 D_i(M-1)+P_i(S-M)=(M+1)S-2M.
\]
For real \(p,r\), \(x^2+x+1\ge|x|\) gives a strictly positive right side unless \(p=r=-1\). For \(pr=0\), it equals \(S>0\). In the exceptional pair \(D_i=1\). Hence \(D_i\) does not divide \(P_i\) over the rationals. At \(u=3\), polynomial nondivisibility follows from the three modular evaluations in the checker since its indicated modulus never divides \(u\). Clearing denominators after polynomial division gives \(L P_i=A D_i+R\) with \(L>0\), \(R\ne0\) and \(\deg R<\deg D_i\). Integral divisibility requires \(D_i(t)\mid R(t)\), which gives an effective cutoff by ordinary univariate polynomial root bounds.

## Fixed terminal coordinates with moving \(j,d\)

Fix \(s\ge3\) and the positive terminal coordinate \(h\). The terminal formula makes \(j\) affine in \(d\) with slope \(s-2-1/h\). This is positive except at \((s,h)=(3,1)\), where \(j=11\) and the fixed-gap theorem applies. When the slope is positive, \(k_i\) is a polynomial in \(d\) of degree \(2i-1\) with leading coefficient \(h\). The polynomial \(D_i\) has odd degree \(2i+1\) and positive leading coefficient. The substituted \(H_j(d)\) has degree at most 12 by its formula above. Hence \(D_6>|H_j(d)|\) for all effectively sufficiently large \(d\), and growth excludes every later stage. For each of the five earlier stages the odd-degree \(D_i\) has a real zero, at which \(P_i\ne0\) by the same real argument. Polynomial division bounds \(d\). The finite exceptional small \(d\)'s also fix \(j\), so \(D\mid H_j(d)\) bounds \(k\). Thus there are effectively finitely many solutions for each fixed *terminal pair* even with varying \(j,d\).

## An obstruction to a fixed finite congruence sieve

For **each** remaining \(s=2\) stage and **every prescribed modulus** \(m\), there are arbitrarily large positive conic parameters \(t,u\) satisfying the Euler equation modulo \(m\) with all three prime candidates units. Put \(E=k(S-1)+1\) and \(Z=prDE\). The checker derives \(p,r\) by the two Vieta changes and obtains the following exact gcds.

| Stage | Three test pairs \((t,u)\) | Gcd of their three \(Z\) values |
|---|---|---:|
| 1 | \((0,0),(3,3),(3,9)\) | 1 |
| 3 | \((0,0),(3,3),(3,9)\) | 1 |
| 5 | \((0,0),(3,3),(1,0)\) | 1 |

For every prime dividing \(m\), some test pair makes \(Z\) a unit at that prime. At 2 and 3 the test pair \((3,3)\) works in every stage. Choose these residues by the Chinese remainder theorem, and take positive representatives with \(t,u\) odd multiples of three, \(u\) arbitrarily large and \(t-u\) arbitrarily large. The conic still holds exactly and \(D\) is a unit modulo \(m\), so the residue \(q=E/D\bmod m\) is a unit satisfying the full Euler equation modulo \(m\). This rules out a proof based solely on a fixed finite list of residue moduli and unit conditions. It gives no integer Euler quotient or proof that \(p,r,q\) are prime.

The remaining issue is simultaneous unbounded growth in the terminal parameters. The stage bounds, the complementary one-parameter finiteness results and the modular restrictions do not resolve that issue. Run `python3 check_sectors.py` to reproduce the integer coefficient and modular checks in `checks.log`.

