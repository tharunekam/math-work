# Exclusion of the smallest Euler prime with two ordinary squares

**Theorem.** For odd \(k\ge3\), no solution of \(k\sigma(n)=(k+1)n+k-1\) has the form \(n=q^9p^2r^2\) with primes \(q<p<r\). Together with the [prime-order theorem](exponent-nine-reductions.md), this excludes the ordinary exponent pair \((2,2)\) in every order. The proof is uniform in every parameter and needs no finite enumeration.

Put \(N=k+1,\ h=q-N,\ A=N(q-1),\ B=kq=A-h\). The primes of \(n\) exceed \(k\), and \(q\equiv1\bmod12\) by the Euler congruence proved in [the middle-prime exclusion](middle-six-two.md). In particular \(h>0\) and \(q\ge13\).

## Divisibility and the exact remainders

We have \(3\mid k\). Indeed \(n\equiv1\bmod3\), \(\sigma(q^9)\equiv1\bmod3\), and each of \(\sigma(p^2),\sigma(r^2)\) is 0 or 1 modulo 3. The hyperperfect equation would give \(\sigma(n)\equiv2\bmod3\) if \(3\nmid k\). Let \(s=\gcd(k,q-1)\), so \(s\ge3\) is odd. It divides \(h,A,B\).

Define \(\Phi(t)=t^2+t+1\) and the odd integers

\[
 \ell=hp-A,\qquad d=Bpr-A(p-1)(r-1)=A(p-1)-\ell r,
 \qquad g=B\Phi(p)\Phi(r)-A p^2 r^2 .
\]

The [pair-gap theorem](exponent-nine-reductions.md) gives \(\ell>0\). Saturation of the two ordinary factors gives \(d>0\) from \(g>0\). The Euler identity, obtained by multiplying the original equation by \(q\), is

\[
     g(1+q+\cdots+q^9)=Np^2r^2+(k-1)q .
\]

It proves \(g>0\) directly, and also \(gq^9<Np^2r^2\), since \(g(1+q+\cdots+q^8)>(k-1)q\). Thus

\[
     pr>q^4\sqrt g,\qquad hp=A+\ell,\qquad
     0<\ell r<A p .                                      \tag{1}
\]

Let \(L=A p^2-B\Phi(p)=\ell(p+1)+h\), and \(G=A p^2-Lr\). Expansion gives

\[
       G r^2=B\Phi(p)+g(r-1),\qquad G(r+1)=L+g .          \tag{2}
\]

In particular \(G>0\). Every one of \(\ell,d,g,G\) is an odd multiple of \(s\).

## Size of the two ordinary remainders

By (1) and \(r>p\) we have \(\ell<A\), \(hp<2A\), and

\[
 \frac pr<\frac{p^2}{q^4\sqrt g}<\frac4{h^2\sqrt g}<\frac13 .
\]

Hence \(hp<A(1+p/r)<4A/3\). Substitution into the same bound gives \(p/r<16/(9h^2\sqrt g)<1/8\), and now \(hp<9A/8\). Here \(g,h\ge s\ge3\). Since \(A<q^2\), (1) also gives

\[
 \frac gr<\frac{Np^2r}{q^9}<\frac{A p^3}{\ell q^8}
    <\frac2{h^3\ell}<\frac1{32},\qquad
 \frac{hA}{r}<\frac{9 A^2}{8pr}<\frac9{8\sqrt g}<1 .     \tag{3}
\]

Since \(\Phi(p)<(9/8)p^2\), (2) yields \(G<(9/8)B(p/r)^2+1/32\). As \(G\ge3\), we deduce \(G<(5/4)B(p/r)^2\). For \(d\) use the exact geometric expansion

\[
  d=\frac{Br}{p^2}+\frac{Bp}{r^2}
       +\frac{g(p-1)(r-1)-B}{p^2r^2}.
\]

After division by \(Br/p^2\), its upper bound is \(1+(p/r)^3+(g/r)(p/r)/B<33/32\) by (3). In summary,

\[
       G<\frac54 B(p/r)^2,\qquad
       d<\frac{33}{32}\frac{Br}{p^2}.                    \tag{4}
\]

## A symmetric integer forces a second lower bound on \(r\)

Put \(w=p+r-1,\ v=pr\). Then \(hv=Aw-d\), and \(\Phi(p)\Phi(r)=v^2+vw+w^2+3w+3\). Substitution in \(g=B\Phi(p)\Phi(r)-A v^2\) gives the exact identity

\[
    j w=3Bh-d^2-hg,\qquad j=h^2 w-(B+2h)d-3Bh .
\]

The integer \(j\) is odd and divisible by \(s^2\). If \(j>0\), then \(s^2\le j<3Bh/r<3\) by (3), impossible. Thus \(j\le-s^2\). From (3) we have \(hg/r<2/(h^2\ell)<1\), so

\[
      d^2=3Bh-hg-jw>(s^2-1)r\ge(8/9)s^2 r.
\]

Combining with (4) gives

\[
                 r>\frac45\,\frac{s^2 p^4}{B^2}.          \tag{5}
\]

For a complementary bound on \(\ell\), (1) and (4) give

\[
 \frac d{Ap}<\frac{33B}{32\ell p^2}<\frac{11}{32}.
\]

As \(p>13\), the identity \(\ell r=A(p-1)-d\) implies \(\ell r>Ap/2\). By (4),

\[
                 \ell^2>\frac{G A^2}{5B}.                 \tag{6}
\]

## The final cancellation

Set

\[
        E=(B-h)G-\ell^2.
\]

This is odd and divisible by \(s^2\), as \(B-h\) is even. Its much smaller exact expression is

\[
         (p+1)E=dG+(h+g-3G)\ell-2hG .                    \tag{7}
\]

To derive it, multiply \(\ell r=A(p-1)-d\) by \(G\) and replace \(Gr\) by \(\ell p+\ell+h+g-G\) from (2). This gives \((p-1)(AG-\ell^2)=dG+\ell(2\ell+h+g-G)\). Subtract \(2hG(p-1)\), use \(hp=A+\ell\), and move the resulting \(-2E\) to the left.

We bound each term in (7).

* From (1), (3), and (4), \(dG/p<(165/128)B^2/(pr)<(165/128)/\sqrt g<1\) and \(h\ell/p<hA/r<1\). Also \(hG/p<(5/4)(hB/r)(p/r)<5/32\).
* Multiply (5) by \(r^2>gq^8/p^2\) from (1). This gives \(r^3>(4/5)s^2g q^8p^2/B^2\), whence
  \[
   \frac{G\ell}{p}<\frac54\frac{BAp^2}{r^3}
      <\frac{25 B^3 A}{16s^2gq^8}<\frac1{16}.
  \]
  Here \(B^3 A<q^8\) and \(s^2g\ge27\).
* From \(gq^9<Np^2r^2,\ r<Ap/\ell\), and (5) we obtain \(g\ell/p<NA^2p^3/(q^9\ell)\) and \(p^3<5AB^2/(4s^2\ell)\). Thus (6) gives
  \[
     \frac{g\ell}{p}
            < \frac{5 N A^3 B^2}{4q^9s^2\ell^2}
            < \frac{25 N A B^3}{4q^9s^2G}<\frac14 ,
  \]
  using \(NAB^3<q^9\) and \(s^2G\ge27\).

Inserting these five bounds into (7) yields

\[
            -\frac12<E<\frac94.
\]

There is no odd multiple of \(s^2\ge9\) in this interval. This proves the theorem.
