# Independent audit of the smallest Euler prime with two ordinary squares

**Verdict.** The proof excludes every odd $k\ge3$ and every triple of primes $q<p<r$ with $n=q^9p^2r^2$. There is no finite remainder. Combining this with the previously audited result that a prime smaller than the ninth-power prime must have exponent at least four rules out $(2,2)$ in every prime order. This is a mathematical audit, with supplementary exact algebra checks. [Proof reviewed](../mccranie-euler-exponent/smallest-two-two.md) · [Prime-order result](../mccranie-euler-exponent/exponent-nine-reductions.md)

## Starting conditions and signs

Write $N=k+1, h=q-N, A=N(q-1), B=kq=A-h$, $M=p^2r^2$ and $S=(p^2+p+1)(r^2+r+1)$. The original equation gives $n-1=k(\sigma(n)-n-1)\ge kn/q$. Thus $q>k$, and oddness gives $q\ge k+2$. Modulo 4 the equation forces $\sigma(n)\equiv2$, since $n$ is odd. Both ordinary prime-power sums are odd, so $q\equiv3\bmod4$ would give the contradiction $4\mid\sigma(q^9)$. Modulo 3, $q\equiv-1$ gives $\sigma(n)\equiv0$ while $Nn+k-1\equiv-2$. Therefore $q\equiv1\bmod12, q\ge13$. Now $n\equiv1\bmod3$, while $\sigma(q^9)\equiv1$ and each ordinary square has divisor sum 0 or 1 modulo 3. The equation gives $k\sigma(n)\equiv2k\bmod3$, forcing $3\mid k$. Hence $s=\gcd(k,q-1)\ge3$ is odd and divides $h,A,B$.

One can check the required sign $\ell=hp-A>0$ directly in this case. Let $D=Nq^9p^2-k\sigma(q^9)(p^2+p+1)$. Isolating the $r^2$ factor gives $Dr^2=k\sigma(q^9)(p^2+p+1)(r+1)-(k-1)>0$. If $t=-\ell=N(q+p-1)-qp>0$ then $p<A/h<q^2$. Multiplication by $(p-1)(q-1)$ gives
$$
tq^9p^2=k(q^{10}+p^3-1)-D(q-1)(p-1).
$$
Consequently $t<kq/p^2+kp/q^9<1-2/q+q^{-6}<1$. Since $t$ is odd, this suffices.

With $g=BS-AM$, the residual $g\sigma(q^9)-NM-(k-1)q$ is exactly $q$ times the original equation’s residual. Thus $g>0$. Since $g\sum_{i=0}^8q^i>(k-1)q$, we also have $gq^9<NM$ and $pr>q^4\sqrt g$. Each ordinary finite geometric factor is strictly below the infinite one, which gives $d=Bpr-A(p-1)(r-1)>0$. The two expressions $L=\ell(p+1)+h, G=Ap^2-Lr$ give $G(r+1)=L+g$, hence $G>0$. Reduction modulo 2 and modulo $s$ separately shows all of $h,\ell,d,g,G$ are odd multiples of $s$.

## Strict bounds

I checked the author’s bounds in order, so each denominator below has an established positive sign.

1. From $0<\ell r=A(p-1)-d<Ap$, first $hp<2A$, then $p/r<4/(h^2\sqrt g)<1/3$. Reinsert this into $hp<A(1+p/r)$ to get $p/r<16/(9h^2\sqrt g)<1/8$ and $hp<9A/8$. These bounds use $s\ge3$ even at the endpoint $h=g=3$.
2. The Euler bound and $r<Ap/\ell$ give $g/r<(9/8)^3/(h^3\ell)<2/(h^3\ell)<1/32$. Similarly $hA/r<9q^4/(8pr)<1$. The exact identity $Gr^2=B(p^2+p+1)+g(r-1)$ and $G\ge3$ give $G<(9/8)B(p/r)^2+G/96<(5/4)B(p/r)^2+G/96$; rearranging the **first** inequality gives $G<(108/95)B(p/r)^2<(5/4)B(p/r)^2$. The exact geometric identity for $d$ bounds $d/(Br/p^2)$ by $1+(p/r)^3+(g/r)(p/r)/B<33/32$.
3. Put $w=p+r-1, v=pr$. In $hg$, substituting $hv=Aw-d$ in the terms $-(hv)^2+B(hv)w+Bh(w^2+3w+3)$ leaves $jw=3Bh-d^2-hg$, with the article’s $j$. It is odd and a multiple of $s^2$ term by term. A positive $j$ would satisfy $j<3Bh/r<3$, so $j\le-s^2$. Then $hg/r<2/(h^2\ell)<1$ gives $d^2>(s^2-1)r\ge8s^2r/9$. Combining with the preceding $d$ bound gives $r>(4/5)s^2p^4/B^2$, since $(8/9)(32/33)^2>4/5$.
4. Also $d/(Ap)<33B/(32\ell p^2)<11/32$, using $B<q^2<p^2$ and $\ell\ge3$. Thus $\ell r/(Ap)>1-1/13-11/32>1/2$. Squaring and using the upper bound for $G$ yields $\ell^2>GA^2/(5B)$.

## Cancellation and contradiction

For $E=(B-h)G-\ell^2$, the residual of the claimed identity
$$
(p+1)E=dG+(h+g-3G)\ell-2hG
$$
splits after inserting $g=(r+1)G-L$. Its constant term is $\ell[L-h-(p+1)\ell]=0$. The coefficient of $G$ is $(p+1)(A-2h)-d-(r-2)\ell+2h=2(A-hp+\ell)=0$. In particular the cancellation uses the exact $r+1$ in the identity for $G$.

Dividing positive terms by $p$ gives upper bounds for their contributions after division by $p+1$. The preceding inequalities give $dG/p<(165/128)B^2/(pr)<1$, $h\ell/p<hA/r<1$ and $hG/p<(5/4)(hB/r)(p/r)<5/32$. Multiplication of the lower bounds for $r$ and $r^2>gq^8/p^2$ gives $G\ell/p<25B^3A/(16s^2gq^8)<1/16$. Finally $g\ell/p<NA^2p^3/(q^9\ell)$. Combining $r>(4/5)s^2p^4/B^2$ with $r<Ap/\ell$ bounds $p^3$ by $5AB^2/(4s^2\ell)$. Using $\ell^2>GA^2/(5B)$ gives $g\ell/p<25NAB^3/(4q^9s^2G)<1/4$. The last two bounds use $s^2g,s^2G\ge27, A,B<q^2, N<q$.

Thus $-3/16-2(5/32)<E<1+1+1/4$, or $-1/2<E<9/4$. Both terms defining $E$ are divisible by $s^2$; $B-h$ is even, and $\ell^2$ is odd. Hence zero is excluded by parity and every positive or negative eligible value has magnitude at least 9. This completes the contradiction.

The independent script expands nine identities in polynomial rings and checks thirteen strict rational margins, including both square-root comparisons. It uses no prime searches and checks no sampled parameter instances. Run `python research-resume/mccranie-smallest-two-two-independent/check.py` from the workspace root. [Script](check.py) · [Output](check.log)
