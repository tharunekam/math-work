# A lower bound on the defect of a two-prime square cofactor

Let \(k\ge3\) be odd and let \(M=p^a r^b\) for odd primes \(p<r\) and positive even exponents \(a,b\). Put \(S=\sigma(M)\) and \(D=(k+1)M-kS\). For a solution of McCranie's equation \(n=Mq^e\) with Euler prime \(q\), the audit shows \(D>0\) and \(q<(k+1)M/D\).

**Theorem.** Every positive \(D\) in this setup satisfies \(D\ge k+4\). If \(Mq^e\) solves McCranie's equation, then, writing \(C=D/k\),

\[
             k\le100000\,C^{11}.
\]

Every such solution satisfies \(D\ge3k+16\) and the absolute bounds

\[
 q<\frac{k+1}{3k+16}M<\frac M3,\qquad q<5M^{45/46}.
\]

For each fixed \(\eta>0\), the condition \(q\ge\eta M\) forces \(M<(5/\eta)^{46}\), giving an effective finite set without fixing \(k\). All even exponents of the ordinary primes and all admissible Euler exponents are included. This leaves open the region of smaller Euler primes. No priority claim is made.

## Reduction when \(D\le kr\)

Set \(N=k+1\), \(u=p+r\), \(v=pr\), \(z=r/p\), and \(d=N(u-1)-v\). Since \(M-D=k(S-M)\ge kM/p\), we have \(k<p\) and hence \(p\ge k+2\). Clearing geometric denominators gives

\[
 dM=k(p^{a+1}+r^{b+1}-1)-D(p-1)(r-1).
\]

When \(D\le kr\), the right side is positive because \(b\ge2\) and \(r^2>(p-1)(r-1)\). Thus \(d\ge1\). With \(h=p-k-1\ge1\), it follows that \(rh<N(p-1)\le(p-1)^2\), so \(r\le p(p-2)\).

If \(a\ge3\), division of the last identity by \(M\) gives

\[
 d<(p-2)(p/r^2+r/p^3).
\]

This upper bound is convex in \(r\) on \([p,p(p-2)]\). At the left endpoint it is \(1-1/p-2/p^2\). At the right endpoint it is \((p-2)^2/p^2+1/[p(p-2)]<1\), since \(4(p-1)(p-2)>p\). This contradiction gives \(a=2\).

Writing \(H=p^2+p+1\), another rearrangement of the equation for \(D\) yields

\[
 r^b[krH-Np^2(r-1)]=kH-D(r-1).
\]

The bracket is nonzero since it is \(Np^2\) modulo \(r\), and \(r>p>N\). Both \(kH\) and \(D(r-1)\) are strictly less than \(r^3\). Therefore \(r^b<r^3\), and \(b=2\).

## The positive odd integers \(d,j\)

In the reduced case put \(w=u-1\). One has

\[
 T=S-M=vw+w^2+3w+3,\qquad kT=v^2-D.
\]

Substitution into \(dT\) gives

\[
 dT=u(u^2-3v-1)-(D-1)(u-1).
\]

Since \(T>uv\) and \(D\ge1\), we get \(d<(u^2-3v)/v=z+1/z-1<z\). Also \(z<N(p-1)/(hp)<N\). Thus \(1\le d\le k\). Both \(d\) and \(w\) are odd.

Substitute \(v=Nw-d\) into \(D=v^2-kT\). The result is

\[
 w(A-w)=d^2-3k-D,\qquad A=(k+2)d+3k.
\]

The right side is less than \(A-1\), since \(d\le k\). For \(1\le w<A\) the product on the left is at least \(A-1\). Moreover \(A\) is even and \(w\) is odd. Hence \(j=w-A\) is a positive odd integer. In particular

\[
 D=\alpha k+\beta^2,\qquad
 \alpha=j(d+3)-3,\qquad \beta=d+j. \tag{1}
\]

The integer \(\alpha\) is odd and at least \(1\), and \(\beta\) is even and at least \(2\). This proves \(D\ge k+4\) when \(D\le kr\). When \(D>kr\), the same bound holds immediately.

## The Euler factor forces growth

First take \(e=1\). If \(D>kr\), then \(C>r>k\), so the claimed bound on \(k\) is immediate. For use in the absolute bound below, we prove the bound on \(k\) directly whenever \(a=b=2\) and \(d>0\), regardless of \(D\). These conditions are enough for the derivation of (1), since \(rh<N(p-1)\) follows from \(d>0\). The full hyperperfect equation gives

\[
 D(q+1)=(k+1)v^2-k+1.
\]

For the fixed odd integers \(d,j\) of (1) define the integer polynomials

\[
 V(X)=(X+1)((X+2)d+3X+j)-d,\qquad
 P(X)=(X+1)V(X)^2-X+1.
\]

We have \(V(k)=v\) and \(D\mid P(k)\). Since \(\alpha k\equiv-\beta^2\pmod D\), and \(\deg(P)\le5\), this implies

\[
 D\mid H_0,\qquad H_0=\alpha^5P(-\beta^2/\alpha).
\]

No division modulo \(D\) is needed. Multiply each monomial \(c_i k^i\) by \(\alpha^5\) and reduce \((\alpha k)^i\) directly. The resulting \(H_0\) is an **odd** integer. Indeed \(\alpha\) is odd, \(\beta\) is even, and \(V(0)=d+j\) is even. Clearing denominators, only the odd constant term of \(P\) survives modulo 2. In particular \(H_0\ne0\).

From (1), \(\alpha\le C\). Also \(\beta\le\alpha+1\), since \((j-1)(d+2)\ge0\). Hence \(d,j\le2C\) and \(X=-\beta^2/\alpha\) satisfies \(|X|\le4C\). Since \(C\ge1\),

\[
 |(X+2)d+3X+j|\le26C^2,\quad |V(X)|\le132C^3,\quad |P(X)|<100000 C^7.
\]

It follows that \(kC=D\le|H_0|<100000 C^{12}\).

Finally take \(e>1\), so \(e\ge5\) by the Euler congruence. Clearing the Euler factor in the equation in the two different ways recalled in the reduction audit gives

\[
 Dq^e=kS(1+q+\cdots+q^{e-1})-(k-1),\qquad
 q^e[(k+1)M-qD]=kS+(k-1)(q-1).
\]

The first identity gives \(q\ge S/C\). The bracket in the second identity is a positive integer. Hence \(q^5<k(S+q)\). If \(q\ge S\), this would give \(q^4<2k\), contradicting \(q>k\). Thus \(q^5<2kS\), and combining the bounds on \(q\) yields \(S^4<2kC^5\). As \(S>M>k^4\), this proves \(k^{15}<2C^5\), which is stronger than required.

## The first possible positive defect cannot extend

Assume \(D<3k+16\). Since \(D\) is odd, \(D\le3k+14\). One has \(r\ge11\). Indeed \(r=7\) forces \(p=5,\ k=3\), and then \(S/M\ge (1+1/5)(1+1/7)=48/35>4/3\), contradicting \(D>0\). Thus \(D\le kr\), and (1) applies. For \(d\ge3\) its right side is at least \(3k+16\). For \(j\ge3\) it is at least \(9k+16\). Hence \(d=j=1\) and \(D=k+4\).

If \(e\ge5\), this contradicts \(k^{15}<2C^5\), since \(C=1+4/k\le7/3\). For \(e=1\) the formula for \(w\) gives \(w=4k+3\), \(u=4(k+1)\), and \(v=(k+1)(4k+3)-1\). Therefore \(u^2-4v=4(k+2)=(r-p)^2\), so \(k+2\) is a square. On the other hand, reduction of \((k+1)v^2-k+1\) modulo \(D=k+4\) gives \(-3\cdot38^2+5=-4327\). The number 4327 is prime by trial division through 65. Since \(D>1\), this gives \(D=4327\), whereas \(D-2=4325\) lies strictly between \(65^2\) and \(66^2\). This contradiction proves \(D\ge3k+16\) for every three-prime hyperperfect solution.

## An absolute bound for the Euler prime

For \(e\ge5\) the preceding inequality gives \(q^5<2kS<2(k+1)M\). Since \(k<p<M^{1/4}\), it follows that \(q<2M^{1/4}\).

For \(e=1\), the integer \(d=N(p+r-1)-pr\) is odd, for all exponents. We split according to its sign.

* If \(d<0\), the first cleared identity gives \(D(p-1)(r-1)>M\). Since \(pr\le M^{1/2}\) and \(k<M^{1/4}\), we obtain \(C>M^{1/4}\).
* If \(d>0\), then \(r\le p(p-2)\), and the convex estimate gives \(a=2\) for every \(D>0\). If \(b\ge4\), the nonzero bracket multiplying \(r^b\) has absolute value at least one. Since \(kH<r^3\), its right side must be negative. Thus \(D(r-1)\ge r^b+kH\), so \(C>r^{b-2}\ge M^{1/3}\). The latter inequality follows from \(p<r\) and \(3(b-2)\ge b+2\) for \(b\ge4\).
* In the remaining case \(d>0,\ a=b=2\), we proved \(k<100000 C^{11}\). Positivity of \(d\) implies \(1/p+1/r>1/(k+1)\), hence \(p<2(k+1)<3k\). From \(r<w+1=(k+2)d+3k+j+1\) and \(d,j\le2C\), we obtain \(r<9kC\). Consequently

\[
 M<729\,k^4 C^2<729\cdot10^{20}C^{46}.
\]

In all cases \(q<(1+1/k)M/C\). Substitution gives \(q<5M^{45/46}\), using \((4/3)(729\cdot10^{20})^{1/46}<5\). For a fixed \(\eta>0\), the condition \(q\ge\eta M\) therefore bounds \(M\) explicitly. Each \(M\) allows only finitely many \(k<p\), \(q<M\), and \(q^e\le kS+(k-1)(q-1)\).

## Relation to prior work

Te Riele defined the auxiliary equation \(D=1\) and gave the prime-adjoining construction as Rule 1. [Rules for constructing hyperperfect numbers, equation (3) and Rule 1](https://www.fq.math.ca/Scanned/22-1/teriele.pdf)

Ibrahim Amin Nicola Shnoudi's October 2026 research overview treats \(D=1\) at every even level \(N=k+1\). Section 4.1 states the two-prime exclusion, exponent collapse, and a quadratic in \(w\) for this special case as Theorems 6.1–6.4, and reports formal verification. This audit independently checks the mathematical implications it uses. It did not recompile Shnoudi's formalization. The quadratic analysis here extends that framework to variable positive \(D\), and the divisibility \(D\mid H_0\) uses the additional Euler factor in the original hyperperfect equation. The report's separate “component quotient” is a different parameter. [Author's overview, §4.1](https://www.academia.edu/179631267/On_the_Almost_Perfect_Number_Conjecture_Overview_of_the_Project) · [Research record](https://doi.org/10.5281/zenodo.23674490)

The [exact arithmetic certificate](verify_defect_identities.py) checks the polynomial identities, the divisor table of the alternate proof, the prime 4327, and the numerical constants with the Python standard library.
