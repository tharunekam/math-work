# Uniform size and remainder bounds for \(q^9p^4r^2\) with \(q<p<r\)

**Theorem.** If an odd \(k\ge3\) and primes \(q<p<r\) give a solution \(n=q^9p^4r^2\), then

\[
 q\ge1024,\qquad p^3<6q^4,\qquad pr<4q^4,\qquad
 0<g/r<\min(1,18q^{-2/5}),
\]

where \(g=kq\sigma(p^4r^2)-(k+1)(q-1)p^4r^2\). The last bound determines \(r\) by one Euclidean division once \(k,q,p\) are specified. The full exponent pattern remains unresolved.

Write \(N=k+1,\ h=q-N,\ A=N(q-1),\ B=kq=A-h,\ F=1+p+p^2+p^3+p^4\). The [pair-gap theorem](exponent-nine-reductions.md), positivity of the saturated product, and the [Euler congruence](middle-six-two.md) give

\[
 \ell=hp-A>0,\quad d=Bpr-A(p-1)(r-1)=A(p-1)-\ell r>0,\qquad
 q\equiv1\bmod12 .
\]

We have \(hp=A+\ell<2A,\ r<Ap/\ell<q^2p/\ell\). The Euler identity \(g\sigma(q^9)=Np^4r^2+(k-1)q\) gives \(g>0,\ gq^9<Np^4r^2\). Also \(hp>A>q^2/5\): all prime factors are at least \(q\), so \(1+1/k< [q/(q-1)]^3<1+4/(q-1)\), whence \(A>(q-1)^2/4>q^2/5\) for \(q\ge13\).

## The first size alternative

The geometric expansion gives

\[
 d=Br/p^4+R,\qquad R=\frac{Bp}{r^2}
       +\frac{g(p-1)(r-1)-B}{p^4r^2},\qquad
 0<R<\frac{q^2p}{r^2}+\frac{pr}{q^8}.
\]

The last summand is less than \(4/q^2\), since \(r<q^2p,\ p<2q^2\). As \(d\ge1\), either \(r>p^4/(3q^2)\) or \(r^2<3q^2p\). The first case gives \(p^3<3q^4\). For the second define \(J=B(r^2+r+1)p-Ar^2(p-1)\), so \(Jp^4=B(r^2+r+1)+g(p-1)\). Thus \(J\) is a positive integer, and \(g/p^3<pr^2/q^8<3p^2/q^6<12/q^2<1/10\). Since \(r^2+r+1<(5/4)r^2\), it follows that \(p^4<2q^2r^2<6q^4p\). In either case \(p^3<6q^4\).

## Excluding \(pr\ge4q^4\) for \(q\ge1024\)

Suppose \(pr\ge4q^4\). Since \(r<q^2p\), \(p>2q\). From \(p^3<6q^4\) we get \(r/p>100\) in this range of \(q\). Thus \(hp<A(1+p/r)<(101/100)q^2\). Also \(q^2p/r^2\le p^3/(16q^6)<6/(16q^2)\), so \(R<5/q^2<1/100\). It follows that

\[
 r>\frac{99p^4}{100q^2},\qquad p^3<\frac{100}{99}q^4,\qquad
 \frac hp<\frac{101}{400},\qquad \frac{h\ell}{p}<\frac{101}{400}.
\]

The last bound follows from \(h\ell/p<hA/r=hpA/(pr)\).

Use the integer \(E=h^2-(p+2)\ell d\), as in [the fourth-power proof](smallest-four-four.md). The identities \(A=hp-\ell,\ B=h(p-1)-\ell,\ \ell r=A(p-1)-d\) give

\[
 E=h^2-V+\frac{Bd(p+2)}{p^4}-(p+2)\ell R,\qquad
 V=\frac{BA(p-1)(p+2)}{p^4}.
\]

As \(0<\ell<hp,\ p>13\), the exact expansion

\[
 h^2-V=h^2(3/p^2-2/p^3)+[h\ell(2p-1)-\ell^2](p-1)(p+2)/p^4
\]

puts \(h^2-V\) strictly between \((9/10)h\ell/p\) and \(3(h/p)^2+(11/5)h\ell/p\). Moreover

\[
 \frac{(p+2)\ell R}{h\ell/p}
   <\frac65\!\left(\frac{q^2p^3}{hr^2}+\frac{p^3r}{h q^8}\right)
   <\frac{6}{16}\!\left(\frac{100}{99}\right)^2
       +6\!\left(\frac{100}{99}\right)^{5/3}q^{-4/3}
   <\frac9{10}.
\]

Here use \(r\ge4q^4/p,\ r<q^2p,\ h>q^2/(5p)\), and \(p^3<(100/99)q^4\). Hence \(E>0\). On the other hand \(d<q^4/p^3+1\) and \(p>2q\), giving

\[
 E<3(101/400)^2+(11/5)(101/400)+(6/5)(1/64+1/(8q))<1.
\]

This contradicts integrality, proving \(pr<4q^4\).

## The Euler defect is smaller than \(r\)

If \(g\ge r\), then \(r>q^8/p^4\) by the Euler identity. With \(p^3<6q^4\), this gives \(q^2p/r^2<216/q^2\), so \(R<220/q^2<1/2\) for \(q\ge1024\). Then \(r>p^4/(2q^2)\). Combining both lower bounds separately with \(pr<4q^4\) gives \(p^3>q^4/4,\ p^5<8q^6\), which would imply \(q^2<4^5 8^3<1024^2\).

For the quantitative estimate, \(g/r<p^4r/q^8\). In the case \(r^2<3q^2p\) this is \(<\sqrt3 p^{9/2}/q^7<26/q\). In the case \(r>p^4/(3q^2)\), \(p^5<12q^6\), so \(g/r<4p^3/q^4<4\cdot12^{3/5}q^{-2/5}<18q^{-2/5}\).

## Bounded check and the remaining equality

For \(13\le q<1024\), enumerate prime \(q\equiv1\bmod12\), odd \(3\le k<q\), and primes \(\max(q,A/h)<p<2A/h\) satisfying \(p^3<6q^4\). For fixed \((q,k,p)\) put \(R_0=Np^4q^9,\ W=kF\sigma(q^9),\ L_0=R_0-W\). The exact ordinary component equation is \(L_0r^2=W(r+1)-(k-1)\), so \(L_0>0\). Also \(L_0r-W=(W-k+1)/r>0\) is strictly smaller than \(L_0\), since \(W/r<L_0\). Thus \(r=\lfloor R_0/L_0\rfloor\). The [integer certificate](verify_smallest_four_two_small_q.py) covers 1,073,883 parameter triples and checks 535,282 original equations after positivity, parity and order tests. It finds zero equalities.

For arbitrary \(q\), take \(P=BF,\ Q=Ap^4,\ L=Q-P=\ell(p^3+p^2+p+1)+h\), and \(G=Q-Lr\). We have \(Gr^2=P+g(r-1)\) and \(G(r+1)=L+g\). Therefore \(0<G<L\), \(r=\lfloor Q/L\rfloor,\ G=Q\bmod L\), and \(G\) is the integer immediately above \(P/r^2\), at distance less than \(18q^{-2/5}\). With \(g=G(r+1)-L\), the remaining necessary and sufficient equality at prime \(q,p,r\) is

\[
       g(1+q+\cdots+q^9)=Np^4r^2+(k-1)q .
\]

The two size alternatives are disjoint and determine on which side of \(q^2\) the largest prime lies. In the first, if \(r\le q^2\) then \(r>q^2/3\) and
\[
  \frac{Br}{p^4}<\frac{q^4}{p^3(p+q)}<\frac12,\qquad
  R<9p/q^2+4/q^2<\frac12.
\]
For the first inequality the proper divisors \(n/p,n/q\) give \(k<pq/(p+q)\), and the second uses \(p^3<6q^4,\ q\ge1024\). This contradicts \(d\ge1\). Thus \(r>q^2\) in the first alternative, and \(p^5<12q^6\) follows from \(pr<4q^4\). In this range \(\ell/(p-N)<q^2/r<1\), exactly as in the [middle-order quotient argument](middle-four-two-remainder.md), so \(q=N+\lfloor kN/(p-N)\rfloor+1\). This leaves only \(k,p\) as free inputs for the original-equation test.

In the second alternative, \(r^2<3q^2p<3\cdot6^{1/3}q^{10/3}<q^4\). Also \(g\ge1,\ gq^9<Np^4r^2\) give \(p^5>q^6/3\). Here the same estimate for \(\ell/(p-N)\) does not force a single quotient for \(q\). Both alternatives remain unresolved.
