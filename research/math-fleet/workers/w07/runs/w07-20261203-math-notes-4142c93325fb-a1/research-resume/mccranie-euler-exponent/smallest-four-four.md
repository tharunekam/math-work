# Exclusion of the smallest Euler prime with two ordinary fourth powers

**Theorem.** No odd \(k\ge3\) and primes \(q<p<r\) give a solution \(n=q^9 p^4 r^4\) of \(k\sigma(n)=(k+1)n+k-1\).

Put \(N=k+1,\ h=q-N,\ A=N(q-1),\ B=kq=A-h,\ \ell=hp-A\), and \(d=Bpr-A(p-1)(r-1)\). As in [the pair-gap reduction](exponent-nine-reductions.md), \(h,\ell,d\) are positive odd integers, \(\ell r=A(p-1)-d\), \(p<2q^2\), \(r<q^2p/\ell\), and \(q\equiv1\bmod12\). For the last congruence see [the middle-prime argument](middle-six-two.md). We will use the identities \(A=hp-\ell\) and \(B=h(p-1)-\ell\).

Define \(g=B\sigma(p^4r^4)-A p^4r^4\). The [Euler profile proof](profile-bound.md) gives \(0<g<2Np^4r^4/q^9\). Expansion of \(g\) gives

\[
   d=\frac{Br}{p^4}+R,\qquad
   R=\frac{Bp}{r^4}+\frac{g(p-1)(r-1)-B}{p^4r^4},\qquad
   0<R<\frac{q^2p}{r^4}+\frac{2pr}{q^8}.
\]

Since \(p>q\), \(r>p\), \(r<q^2p\), and \(p<2q^2\), this implies \(R<1/q+8/q^2<1/8\) for \(q\ge13\). Therefore

\[
 r>\frac{7p^4}{8q^2},\qquad
 \ell<\frac{8q^4}{7p^3},\qquad
 d<\frac{q^4}{\ell p^3}+\frac18,\qquad
 p^3<\frac87q^4.                                         \tag{1}
\]

For the opposite lower bound on \(r\), let \(G=B\sigma(p^4)r-Ap^4(r-1)\). Its exact identity

\[
    G r^4=B\sigma(p^4)+g(r-1)
\]

shows that \(G\) is a positive integer. The normalized first term is \(B\sigma(p^4)/r^4<(5/4)q^2(p/r)^4<(5/4)(8/7)^4/q^2<1/50\) by (1). The normalized second term is less than \(2p^4r/q^8\). Consequently

\[
 r>\frac{49q^8}{100p^4},\qquad p>\frac45q^{6/5},\qquad
 pr>\frac35q^{17/4},\qquad hp<\frac{11}{10}q^2 .         \tag{2}
\]

The second bound follows from \(r<q^2p\). For the third, use the weighted geometric mean of \(pr>(7/8)p^5/q^2\) and \(pr>(49/100)q^8/p^3\) with respective weights \(3/8,5/8\), and \((7/8)^3(49/100)^5>(3/5)^8\). The last bound uses \(hp=A+\ell<A(1+p/r)\) and \(p/r<8/(7q)\).

## An integer between zero and one

Let \(E=h^2-(p+2)\ell d\), and \(V=BA(p-1)(p+2)/p^4\). From \(\ell r=A(p-1)-d\) we have

\[
   E=h^2-V+\frac{Bd(p+2)}{p^4}-(p+2)\ell R.
\]

The two identities for \(A,B\) give exactly

\[
 h^2-V=h^2(3/p^2-2/p^3)
  +[h\ell(2p-1)-\ell^2](p-1)(p+2)/p^4.                  \tag{3}
\]

Since \(0<\ell<hp\), (3) exceeds \((h\ell/p)(p-1)^2(p+2)/p^3>(9/10)h\ell/p\). On the other hand \(p+2<(6/5)p\), so

\[
 \frac{(p+2)\ell R}{h\ell/p}
 <\frac65\left(\frac{q^2p^3}{hr^4}+\frac{2p^3r}{h q^8}\right)
 <\frac{3}{q^3}+\frac{3}{q^{2/3}} .
\]

For the first term insert \(r>(7/8)p^4/q^2,\ p>q,\ h\ge1\). For the second use \(r<q^2p,\ p^3<(8/7)q^4,\ h\ge1\). This proves \(E>0\) for \(q\ge1024\).

For the reverse bound, discard the negative \(R\) term. By (2),

\[
 3h^2/p^2<9q^{-4/5},\qquad
 h\ell/p<\frac{11q^4}{10pr}<\frac{11}{6}q^{-1/4}.
\]

The second summand in (3) is less than \((11/5)h\ell/p\) because \((p-1)(p+2)/p^2<11/10\). Finally by (1), (2) and \(p+2<(6/5)p\),

\[
 \frac{Bd(p+2)}{p^4}
 <\frac65\left((q/p)^6+q^2/p^3\right)<7q^{-6/5}.
\]

Combining gives \(E<9q^{-4/5}+(121/30)q^{-1/4}+7q^{-6/5}<1\) for \(q\ge1024\). This contradicts integrality.

## Finite remainder

For \(q<1024\), enumerate the primes \(q\equiv1\bmod12\), odd \(1\le h\le q-4\), and odd \(\ell\equiv-A\bmod h\) with \(\ell<8q/7\) by (1). Recover \(p=(A+\ell)/h\) and keep prime \(p>q\) with \(7\ell p^3<8q^4\) and \(100p^5>49q^6\). Enumerate odd \(d\equiv A(p-1)\bmod\ell\) using (1). Recover \(r\), apply (1) and (2), and check the original equation. The [standard-library integer certificate](verify_smallest_four_four.py) finds 15 admissible pairs and 9 original equations, with zero equalities.
