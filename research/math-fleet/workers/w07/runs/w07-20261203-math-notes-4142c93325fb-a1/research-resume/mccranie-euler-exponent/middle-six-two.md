# Exclusion of the middle Euler prime with ordinary exponents six and two

**Theorem.** For odd \(k\ge3\), no solution of \(k\sigma(n)=(k+1)n+k-1\) has the form \(n=p^6q^9r^2\) with primes \(p<q<r\).

The proof uses the [three-prime Euler profile](profile-bound.md), the [pair-gap theorem](exponent-nine-reductions.md), and exact integer enumeration in [verify_middle_six_two.py](verify_middle_six_two.py).

Write \(N=k+1\), \(u=p-N\), \(U=N(p-1)\), and

\[
  \ell=pq-N(p+q-1),\qquad
  d=kpqr-N(p-1)(q-1)(r-1).
\]

The pair gap gives \(\ell>0\). Saturating all prime factors strictly increases abundancy, so \(d>0\). Each of \(u,\ell,d\) is an odd positive integer. Indeed \(p>k\) and oddness gives \(p\ge k+2\). Direct expansion gives

\[
   u q=U+\ell,\qquad \ell r=U(q-1)-d.                   \tag{1}
\]

In particular \(\ell<U\), \(U<p^2\), \(r<p^2q/\ell\), and \(u<2p^2/q\). The Euler prime satisfies \(q\equiv1\bmod12\): its exponent is odd, and \(q\equiv-1\bmod3\) would imply \(\sigma(q^9)\equiv0\bmod3\) but \(Nn+k-1\equiv-N+k-1\equiv1\bmod3\). All primes of \(n\) exceed \(k\ge3\), and the two other powers are squares coprime to 3.

## Lemma 1

\[
   q^2>p^3/9,\qquad q^9<2Np^6r^2,\qquad
   \ell<\sqrt2\,p^{11/2}/q^{7/2}.                          \tag{2}
\]

For the first inequality initialize both ordinary slots saturated in the Euler profile with \(\Lambda=3k(q-1)\), \(K=28\). Its stopping bound \(28k(p-1)(r-1)<28p^4q<q^9\) cannot hold. Thus \(p^6\le\Lambda(r-1)<3p^3q^2\) or \(r^2\le\Lambda(p-1)<3p^2q\). In the second case making \(r^2\) exact again precludes stopping, since \(28k(p-1)r^2<84p^4q<q^9\). Then \(p^6\le\Lambda r^2<9p^3q^2\). We used \(q>p\) and \(q\ge13\).

The middle bound is the Euler component inequality. Explicitly, for \(g=kq\sigma(p^6r^2)-N(q-1)p^6r^2>0\), the Euler identity yields \(q^9g=k\sigma(p^6r^2)+(k-1)(q-1)<2Np^6r^2\), using \(q<\sigma(p^6r^2)\) from the profile proof. The last inequality of (2) follows by inserting \(r<p^2q/\ell\).

## Lemma 2

If \(p\ge10000\), the even integer

\[
    E=u^2\ell d-p+4(u+1)
\]

satisfies \(0<E\ell d<250\).

To prove this, expand the definition of \(g\):

\[
 d=\frac{kqr}{p^6}+\frac{kqp}{r^2}
       +\frac{g(p-1)(r-1)-kq}{p^6r^2}.                    \tag{3}
\]

Set \(z=(u+1)/p\), \(t=1-z=k/p\). We have \(u<6\sqrt p\) by (1) and (2), so \(z<0.061\) for \(p\ge10000\). Also \(U/p^2=t+u/p^2>0.93\). Hence \(u>0.93p^2/q\), and (2) implies

\[
   \frac{\ell}{u^2}
     <\frac{\sqrt2}{0.93^2}(p/q)^{3/2}<2.                 \tag{4}
\]

Write the contribution to \(u^2\ell d\) of the first term of (3) as \(F\). Using (1) exactly,

\[
  F=\frac{k(U+\ell)}{p^6}\,[U(U+\ell-u)-du].
\]

The remaining contribution \(R=u^2\ell d-F\) satisfies \(0<R<2u^2/p\). Its positivity follows because \(kqp/r^2>kq/(p^6r^2)\). For its upper bound discard the negative summand. The \(kqp/r^2\) contribution to \(Rp/u^2\) is

\[
    \frac{\ell k q p^2}{r^2}<\frac{p^5q^2}{r^3}
       <\frac{2^{3/2}p^{31/2}}{q^{23/2}}
       <\frac{2^{3/2}3^{23/2}}{p^{7/4}}<1.
\]

Here \(r>q^{9/2}/(\sqrt2 p^{7/2})\). For the \(g\) term, (2) and its proof give \(g<2Np^6r^2/q^9\), so its contribution to \(Rp/u^2\) is less than \(2Np^2\ell r/q^9<2p^5/q^8<1\).

Dropping \(-du\) and using \(U<p^2\), \(U+\ell<2p^2\), \(U+\ell-u<2p^2\) gives \(F<4p\). Consequently \(u^2\ell d<4p+2u^2/p<4p+72<5p\).

To estimate \(E\), factor

\[
 F=p\,t\left(t+\frac{u+\ell}{p^2}\right)
        \left(t+\frac u{p^2}\right)
        \left(t+\frac{\ell}{p^2}\right)
      -\frac{k(U+\ell)du}{p^6}.
\]

Each of the three bracketed factors lies in \([t,2)\). Replacing them successively by \(t\) changes their product with \(pt\) by at most \(8(u+\ell)/p\). The last term in absolute value is less than \(2du/p^3<10/(up^2)\) by \(u^2\ell d<5p\). Also \(2z^2\le t^4-1+4z\le6z^2\), since \(0<z<1\). It follows that

\[
  E>2(u+1)^2/p-10/(up^2)>0.
\]

For the upper bound use \(R<2u^2/p\), \(6(u+1)^2\le24u^2\), and (4):

\[
   E<\frac{24u^2+8(u+\ell)+2u^2}{p}\le50u^2/p .
\]

Multiplication by \(\ell d<5p/u^2\) proves the lemma.

## The two finite checks

For \(p\ge10000\) enumerate positive even \(E\) and positive odd \(\ell,d\) with \(E\ell d<250\). Equation (1) and \(p=u^2\ell d+4(u+1)-E\) imply

\[
       u\mid(4-E)(3-E)+\ell.
\]

The right-hand side is positive because consecutive integers have nonnegative product and \(\ell>0\). Enumerate its positive divisors \(u\), recover \(p,k,q,r\) from their formulas, and test the original equation. No primality checks are required in this branch because even the resulting larger integer set yields no equality. There are 721 triples \((E,\ell,d)\), 2462 divisors with multiplicity and 55 equation checks after parity, ordering and divisibility filters.

For \(p<10000\) enumerate odd primes \(p\ge5\), odd \(u\le p-4\) with \(u<6\sqrt p\), and odd \(0<\ell<U\) with \(\ell\equiv-U\bmod u\) and \(\ell^4<4\cdot3^{14}p\), from (2). Recover \(q=(U+\ell)/u\). Use \(q>p\), \(q\equiv1\bmod12\), (2), and \(q^8<84k^2p^{12}\) from the [individual power bound](exponent-nine-reductions.md). The last inequality implies \(q<10000^2\) in this branch, so primes up to 10000 suffice for its primality check. Formula (3) gives

\[
  d<\frac{kqU(q-1)}{\ell p^6}+\frac{2Nkp^7}{q^8}+1.
\]

Use (1) for the first term, \(r^2>q^9/(2Np^6)\) for the second, and \(2Np r/q^9<2p^4/q^8<1\) for the \(g\) term. Enumerate the odd positive \(d\) in this bound satisfying \(d\equiv U(q-1)\bmod\ell\) and recover \(r\). There are 1895 choices of \((p,u,\ell,q)\), and 78 original-equation checks after ordering and the Euler component inequality.

The [certificate](verify_middle_six_two.py) uses Python standard-library integer arithmetic. Both branches return zero equalities.
