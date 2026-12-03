# Independent audit of the smallest-prime residual at exponents $(9,4,2)$

Suppose $k\sigma(n)=(k+1)n+k-1$, $k\ge3$ odd, and $n=q^9p^4r^2$ for primes $q<p<r$. Use $N=k+1$, $h=q-N$, $A=N(q-1)$, $B=kq$, $\ell=hp-A$, and $g=B\sigma(p^4r^2)-Ap^4r^2$. The existing reduction gives $q\ge1024$, $q\equiv1\pmod{12}$, $0<g<r$ and two disjoint size alternatives. I checked the algebra and the use of strict integer remainders against the earlier independent review. I did not repeat its bounded enumeration. [Smallest-order reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md) · [Earlier independent review](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-smallest-four-two-independent/review.md)

## A coupled ceiling in the branch $r^2<3q^2p$

Let $d=A(p-1)-\ell r$ and $J=B(r^2+r+1)p-Ar^2(p-1)$. These are positive odd integers. In this branch $p^5>q^6/3$. Then

$$
0<dJ-\frac{B^2}{p^3}<64q^{-4/5}\le\frac14,
\qquad dJ=\left\lceil\frac{(kq)^2}{p^3}\right\rceil .
$$

In particular, the odd integer on the right, determined by $k,q,p$, must factor as $dJ$. Its two factors also satisfy $J=(r+1)d-\ell$. Moreover $s=\gcd(k,q-1)$ divides $A,B,h$, hence divides both $d$ and $J$. Thus $s^2$ divides the ceiling. Since $p$ divides neither $k$ nor $q$, the residue of $B^2$ modulo $p^3$ is nonzero and must exceed $(1-64q^{-4/5})p^3$.

There is also a lower bound on the ceiling. Since $4\mid A$, reducing the defining formulas for $d,J$ gives $dJ\equiv r(r^2+r+1)\equiv3\pmod4$, using $B^2p^2\equiv1\pmod4$. The integer $s$ is odd. If $3\mid k$ then $3\mid s$, and $dJ/s^2\equiv3\pmod4$ gives $dJ\ge3s^2\ge27$. If $3\nmid k$, the original equation modulo 3 gives $\sigma(p^4)\sigma(r^2)\equiv2$, since $q\equiv1$ and $n\equiv1$. Thus $r\equiv-1$ and $p\equiv1\pmod3$. Reducing $d,J$ modulo 3, using $3\mid A$ and $3\nmid Bp$, gives $dJ\equiv r(r^2+r+1)\equiv2$. Now $s^2\equiv1\pmod{12}$, so $dJ/s^2\equiv11\pmod{12}$ and $dJ\ge11s^2$. In particular **$dJ\ge11$ and $p^3<4B^2/43$** throughout this branch.

For the estimates write

$$
d=a+b+\epsilon,\qquad
a=\frac{Bp}{r^2},\quad b=\frac{Br}{p^4},\quad
0<\epsilon=\frac{g(p-1)(r-1)-B}{p^4r^2}<\frac{g}{p^3r}.
$$

The exact identity $Jp^4=B(r^2+r+1)+g(p-1)$ gives
$J=J_0+c$, where $J_0=Br^2/p^4$ and $c=[B(r+1)+g(p-1)]/p^4>0$. Also $c/J_0<1/r+1/r^2+1/B<1$ because $p<r$ and $g<r$. Therefore $J<2J_0$. Since $aJ_0=B^2/p^3$, it remains to upper-bound $ac+bJ+\epsilon J$. With $B<q^2$ and $p>q$,

$$
ac<2q^4/p^4+q^2/p^3<7q^{-4/5}.
$$

Indeed the first term is less than $2\cdot3^{4/5}q^{-4/5}$ from $p^5>q^6/3$, and the second is less than $q^{-1}$. Also $r^2<3q^2p$ gives

$$
bJ<2q^4 r^3/p^8
<2\cdot3^{3/2}q^7/p^{13/2}
<2\cdot3^{14/5}q^{-4/5}<54q^{-4/5}.
$$

Finally $\epsilon J<2q^2gr/p^7<2q^2r^2/p^7<6q^4/p^6<6q^{-2}<q^{-4/5}$. All three contributions are positive. This proves the strict bound, with room in the constant. Expanding the definitions verifies $J-(r+1)d=-\ell$ exactly.

## Variable cyclotomic moduli

Write $m=p^2r$, $S=\sigma(q^9)$ and $C_+=q^4+q^3+q^2+q+1$, $C_-=q^4-q^3+q^2-q+1$. Both $C_\pm$ are odd divisors of $S$. Since each prime of $n$ exceeds $k$, the original equation implies $\gcd(n,\sigma(n))=1$. Every odd prime dividing $S$ is coprime to $N$ and $k-1$ as well. In fact $gS=Nm^2+(k-1)q$ and $\gcd(N,k-1)=2$. An odd common prime of $N$ and $S$ would have to divide $q$, and one dividing $k-1$ and $S$ would have to divide $m$. Both are impossible.

Upon multiplication by $N$ the Euler identity gives $(Nm)^2\equiv-(k^2-1)q\pmod{C_\pm}$. Modulo $C_+$, $q^5=1$, so $q$ is the square of $q^3$. Modulo $C_-$, $(-q)^5=1$, so $-q$ is the square of $(-q)^3$. Consequently **$-(k^2-1)$ must be a unit square modulo $C_+$, and $k^2-1$ must be a unit square modulo $C_-$**. These are genuine variable-modulus tests. The argument provides no reason either test must fail at every admissible pair $q,k$.

## Size of an approximation from the Euler square identity

Let $u=g(q+1)/2$, $w=N/2$, $H=q^8+q^6+q^4+q^2+1$. Then $uH=wm^2+(w-1)q$, and $\alpha=\sqrt{u/w}$ is irrational by the audited square-ratio obstruction at exponent nine. Set $C=8q^4+4q^2+3$. The polynomial identity $64H-C^2=40q^2+55$ yields the exact norm equation

$$
w(8m)^2-uC^2=u(40q^2+55)-64(w-1)q.
$$

Here $w<u$, because $N<q$ and $g\ge1$. Thus $8m/C>\alpha>1$. Also $8m/C<2\alpha$ because $40q^2+55<C^2$. In fact the ordinary square root is forced by $k,q,g$ through a second ceiling in both size branches:
$$
0<m-\alpha C/8<\frac{\alpha(40q^2+55)}{16C}<\frac{\alpha}{3q^2}<1,
\qquad m=\lceil\alpha C/8\rceil .
$$
The first upper bound follows by subtracting squares in the norm identity and using $8m/C+\alpha>2\alpha$. The next bound follows from $3q^2(40q^2+55)<16C$. For the last one, $A>q^2/5$ implies $(q+1)/N<5$, and $g<r<4q^4/p<4q^3$. Thus $\alpha<\sqrt{20}\,q^{3/2}$ and $q\ge1024$ suffices.

Let $D=\gcd(C,8m)=\gcd(C,p^2r)$, using oddness of $C$. The reduced denominator of $8m/C$ is $C/D$. Its scaled approximation error is

$$
(C/D)^2(8m/C-\alpha)
=\frac{\alpha^2(40q^2+55)-64(w-1)q/w}
       {D^2(8m/C+\alpha)}
>\frac{10\alpha q^2}{D^2}.
$$

Indeed the numerator exceeds $\alpha^2(40q^2-64q)>30\alpha^2q^2$ for $q\ge13$, and the denominator is below $3D^2\alpha$. In particular, if $D=1$, this approximant fails the necessary error bound $|x-a/b|<1/b^2$ for a regular continued-fraction convergent. If $D>1$, then $D\ge p>q$ and that conclusion does not follow from this estimate. The norm has variable coefficients and a nonzero right side. Irrationality alone does not give a Pell contradiction. [Square-ratio audit](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1-addendum/independent-square-ratio.md)

The coupled ceiling is necessary in the small-$r$ branch. The large-$r$ quotient and Euler test from the original reduction also remain necessary in their stated range. I found no incompatibility that excludes every candidate in either branch.
