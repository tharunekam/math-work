# The case \(e=9,\ q=k+2\) is impossible

**Theorem.** A three-prime solution \(p^a r^b q^9\) with \(p<r\) cannot have \(q=k+2\). This excludes the nearest arithmetically possible Euler prime for every odd \(k\) and both ordinary exponents.

Put \(k=q-2,\ N=q-1,\ A=(q-1)^2,\ B=q(q-2)=A-1\), \(M=p^a r^b,\ S=\sigma(M)\). The Euler prime satisfies \(q\equiv1\bmod12\). Indeed \(q\equiv1\bmod4\) and \(q>3\). If \(q\equiv-1\bmod3\), then \(\sigma(q^9)\equiv0\bmod3\), whereas \(n\equiv-1\bmod3\) and \(Nn+k-1\equiv-2\not\equiv0\bmod3\). Thus \(q\ge13\) and \(A\ge144\).

The previous [pair-gap theorem](exponent-nine-reductions.md) forces \(\ell=p-A>0\), since \(pq-N(p+q-1)=p-A\). Write

\[
 g=BS-AM>0,\quad q^9 g=kS+(k-1)(q-1),\quad
 d=Bpr-A(p-1)(r-1)=A(p-1)-\ell r>0.
\]

These follow from the exact Euler identity and \(S/M<pr/[(p-1)(r-1)]\). Both \(d,\ell\) are odd. Since \(r>p\),

\[
     1\le\ell<A,\qquad A<p<2A,\qquad r<Ap/\ell .
\]

Clearing the geometric factors gives

\[
 dM=B(p^{a+1}+r^{b+1}-1)+g(p-1)(r-1),\qquad g<2NM/q^9.
\]

## The smaller ordinary exponent is two

If \(a\ge4\), then

\[
       d<Bp/r^2+Br/p^4+2Npr/q^9.
\]

If \(r<2p\), the first term is below \(B/p=1-(\ell+1)/p\). Multiplying the sum of the remaining terms by \(p\) gives less than \(2/p+32/q^2<1\), since \(p<2q^2\). This would give \(d<1\). If \(r\ge2p\), the first term is below \(1/4\). The second is less than \(1/(\ell p)\) by \(r<Ap/\ell,\ B<A<p\). The third is less than \(16/(\ell p)\), since \(2NAp^3/q^9<16\). Again \(d<1\). Thus \(a=2\).

For all \(b\ge2\) it now follows that

\[
 d<1+\frac{Ar}{p^2}<1+\frac A\ell,\qquad
 \frac{q^4}{2\ell}<\frac{A(A-2)}{\ell}<r<\frac{2A^2}{\ell}.      \tag{1}
\]

Indeed \(Bp/r^b<1\), and \(2Np^3/q^9<16/q^2<1\) absorbs the \(g\) term into \(Ar/p^2\). The lower bound for \(r\) follows from \(\ell r=A(p-1)-d\), and \(A(A-2)>q^4/2\) for \(q\ge13\).

## Handling \(b\ge4\)

Put \(H=p^2+p+1\). The identity \(BS-AM=g\) gives the positive integer bracket

\[
 r^b[Ap^2-r(Ap^2-BH)]=BH+g(r-1).
\]

Here \(g(r-1)/r^b<2Np^2r/q^9<16/\ell\). If \(\ell\ge33\), then \(r^b<2BH<4Ap^2<p^4\), a contradiction. Consequently \(\ell\le31\). The component bound for \(r\), namely \(r^b<2Np^2 q^9<8q^{14}\), and (1) now imply \(q^2<128\ell^4\). Thus \(q<12\ell^2\) in this entire case.

## Handling \(b=2\) and \(\ell\ge49\)

Put \(w=p+r-1,\ v=pr\). As \(A=B+1\), one has \(v=Aw-d\). Also \(S=v^2+vw+w^2+3w+3\). Substituting in \(g=BS-AM\) gives

\[
 jw=3B-d^2-g,\qquad j=w-(B+2)d-3B.
\]

The integer \(j\) is odd. From \(g<2N p^2r^2/q^9<8r^2/A^2\) and \(d<1+Ar/p^2<2r/A\), one obtains

\[
 1\le|j|<3A/r+12r/A^2<3A/r+24/\ell.
\]

When \(\ell\ge49\), this forces \(r<6A,\ d<7\), and \(|j|<3+72/A<4\). Thus \(d\in\{1,3,5\}\) and \(j\in\{-3,-1,1,3\}\). For each pair define polynomials \(B(q)=q(q-2),\ w(q)=(B(q)+2)d+3B(q)+j,\ v(q)=(B(q)+1)w(q)-d\), and use them to form \(S(q)\) and \(g(q)=3B(q)-d^2-jw(q)\). The Euler equation implies \(q\mid -2S(0)+3\). This is a nonzero odd integer. Only two choices of a prime divisor \(q\equiv1\bmod12\) survive across the twelve pairs, and both fail the exact Euler equation.

## Handling \(b=2\) and \(\ell\le47\)

Let \(\mathcal A=Nq^9,\ \mathcal B=k\sigma(q^9),\ E=\mathcal A p^2-\mathcal B H,\ R=\mathcal A p^2\). From the component identity for the ordinary prime \(r\) one has \(0<R/E-r<1\), as in the [exponent-13 proof](exclude-thirteen.md). In fact

\[
 R/E-r=\frac{\mathcal B H+(k-1)(r-1)}{Er^2}<2/r.
\]

The first numerator term is \(R-E<Er\), and \(E>k-1\) follows from the next formula. With \(E_\infty=Ap^2-BH=\ell(p+1)+1\) and \(\eta=kH/q^9\) we have

\[
 E=\frac{q^9 E_\infty+kH}{q-1},\qquad
 \frac{R}{E}=\frac{A p^2}{E_\infty+\eta}
       =\frac{(p-\ell)p^2}{\ell(p+1)+1}-\epsilon,
 \qquad 0<\epsilon<\frac{8}{q^2\ell^2}.
\]

For the last estimate, \(\eta<2p^2/q^8\), \(E_\infty>\ell p\), and \(p<2A<2q^2\). Long division gives exactly

\[
 \frac{(p-\ell)p^2}{\ell(p+1)+1}
   =\frac{T}{\ell^3}-\frac{C_\ell}{\ell^3 E_\infty},\qquad
 T=\ell^2p^2-\ell(\ell^2+\ell+1)p+(\ell^3+2\ell^2+2\ell+1),
 \quad C_\ell=(\ell+1)^2(\ell^2+\ell+1).
\]

Thus \(T-\ell^3r\) is a positive integer strictly below

\[
   15\ell^3/q^2+8\ell/q^2+4\ell^4/q^4.
\]

Here \(C_\ell\le12\ell^4,\ E_\infty>\ell A>(4/5)\ell q^2\), and \(2\ell^3/r<4\ell^4/q^4\) by (1). If \(q\ge6\ell^2+13\), the displayed sum is less than \(15/36+8/36+4/1296<1\), a contradiction.

## Finite completion

For each remaining odd \(\ell\le47\) the permitted bounds on \(q\) give \(p=(q-1)^2+\ell\) directly. The [exact Python certificate](verify_nearest_euler_nine.py) uses \(r=\lfloor R/E\rfloor\) and checks the ordinary component equation \(r^b(R-rE)=\mathcal B H+(k-1)(r-1)\). It covers all 3,416 small-\(\ell\) quadratic choices and 2,040 higher-exponent choices, with \(b\le16\) from the uniform exponent theorem, and the two prime-divisor choices of the large-\(\ell\) argument. All fail. In the small-\(\ell\) checks even composite values of \(p\) and \(r\) are allowed, so no primality filtering on these two bases affects exhaustion.
