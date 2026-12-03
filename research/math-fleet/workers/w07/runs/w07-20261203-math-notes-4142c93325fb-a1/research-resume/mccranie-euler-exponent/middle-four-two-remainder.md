# An exact two-variable reduction for the middle order \(p^4q^9r^2\)

The case \(p<q<r\) with exponents \(4,9,2\) remains open in this audit. The following formulas determine both larger primes from \(k,p\), and give an exact remaining equality.

Let \(N=k+1\), \(u=p-N\), and \(F=p^4+p^3+p^2+p+1\). With \(h=q-N\), set \(\ell=uh-kN=pq-N(p+q-1)>0\), \(A=N(q-1)\), and \(B=kq\). The saturated three-prime gap \(d=Bpr-A(p-1)(r-1)\) is positive, and \(\ell r=N(p-1)(q-1)-d\). These sign statements follow from the [pair-gap reduction](exponent-nine-reductions.md).

**The first quotient.** The proper divisors \(n/p,n/q\) yield \(k<pq/(p+q)<q/2\). In fact \(r>q^2\). If \(r\le q^2\), the Euler identity and positivity of \(g=B F(r^2+r+1)-Ap^4 r^2\) would give

\[
 q^9\le gq^9=kF(r^2+r+1)+(k-1)(q-1)
 <\frac{5}{8}q^5(q^4+q^2+1)+\frac{q^2}{2}<q^9
\]

for \(q\ge13\), using \(F<(5/4)p^4\). Put \(U=N(p-1)\). Since \(uq=U+\ell\) and \(\ell r<Uq\), we have \(\ell/u<q^2/r<1\). Hence

\[
        h=\left\lfloor kN/u\right\rfloor+1,\qquad
        q=N+h,\qquad 0<\ell<u.                            \tag{1}
\]

**The second quotient.** Define \(P=BF,\ Q=Ap^4\), and \(L=Q-P\). The identities \(A=hp-\ell,\ B=h(p-1)-\ell\) give the exact positive denominator

\[
       L=\ell(p^3+p^2+p+1)+h .
\]

With \(G=Q-Lr\), expansion gives \(G r^2=P+g(r-1)\), so \(G>0\). The [Euler defect bound](profile-bound.md) gives

\[
 \frac{g}{r}<\frac{2Np^4r}{q^9}
       <\frac{2p^7}{\ell q^8}<\frac{2}{\ell q},
 \qquad
 0<G-\frac P{r^2}<\frac{2p^7}{\ell q^8}.                 \tag{2}
\]

Here \(r<p^2q/\ell\). Since \(r>q^2\), \(P/r^2<(5/4)kp^4/q^3<(5/4)p^2\). Thus \(G<(5/4)p^2+2/q<p^3<L\). Consequently

\[
        r=\lfloor Q/L\rfloor,\qquad G=Q\bmod L,\qquad
        g=G(r+1)-L.                                       \tag{3}
\]

In particular \(G\) must be the integer immediately above \(P/r^2\) and lie within the one-sided interval (2).

**Exact remaining test.** For any odd \(k\ge3\) and prime \(p>k+1\), form (1) and (3). Retain the prime order \(p<q<r\), \(q\equiv1\bmod12\), and the displayed positive gaps. For these integers the original equation is equivalent to

\[
         g(1+q+\cdots+q^9)=Np^4r^2+(k-1)q.               \tag{4}
\]

Indeed (3) gives \(g=kqF(r^2+r+1)-N(q-1)p^4r^2\), and multiplying (4) out and using \((q-1)(1+\cdots+q^9)=q^{10}-1\) recovers \(q\) times the original equation.

The outstanding difficulty is to rule out (4) for the coupled remainders in (1) and (3), uniformly in the two unrestricted integers \(k,p\). Rational separation alone at (2) gives a gap as small as \(1/r^2\); the proven upper width \(2p^7/(\ell q^8)\) can substantially exceed that spacing. Even the size regime \(q\) proportional to \(p\) and \(r\) proportional to \(q^2\) survives every logarithmic profile in the [pattern calculation](exponent-nine-patterns.md). No exhaustive result for these two unrestricted variables follows from the quotient formulas.
