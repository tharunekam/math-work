# Rational formulas for an integral input when two heights are fixed

Fix distinct positive integers \(a<b\) and \(u<v\). Allow any positive integer \(c\) for which both \(u\) and \(v\) make
\[
F_c(x)=(1+ax)(1+bx)(1+cx)
\]
a square. Suppose a fixed rational function \(f\in\mathbb Q(z)\) gives a positive integer \(f(c)\) with \(F_c(f(c))\) square for infinitely many such \(c\). Then
\[
f(z)=u,\qquad f(z)=v,\qquad\text{or}\qquad f(z)=\frac{z-a-b}{ab}.
\]
The last formula is integral precisely on \(c\equiv a+b\bmod ab\), and \(F_c(f(c))=((c-a)(c-b)/(ab))^2\). This classification covers every numerator and denominator degree. Each other rational formula can succeed at only finitely many of the simultaneous integral specializations. The proof gives no effective bound for those exceptional coefficients.

## Reduction to four square classes

Divide \(f\) into its polynomial part and a proper rational remainder. Multiply by a positive integer clearing the polynomial coefficients. On every sufficiently large positive integer at which \(f\) is integral, the scaled remainder is an integer of absolute value less than one. Infinitely many such arguments force it to vanish identically. A nonconstant \(f\) therefore is a polynomial with positive leading coefficient \(L\).

Let \(d_h\) be the positive squarefree part of \((1+ah)(1+bh)\), for \(h=u,v\). Write \(r=-1/u,\ s=-1/v\). The fixed-input constraints are \(1+uc=d_u P^2,\ 1+vc=d_v Q^2\). The field of these two square roots over \(\mathbb Q(z)\) is biquadratic. Its smooth curve has two geometric points over infinity, at each of which \(z\) has pole order two. If adjoining a square root of \(F_z(f)\) gives a geometrically connected quadratic extension, these two points are unramified because both valuations are even. The covering curve then has four geometric points at infinity. Siegel's integral-point theorem gives only finitely many integral specializations. The original square roots and ordinate supply integral coordinates after clearing fixed denominators. An extension of constants also excludes infinitely many rational specializations. Thus \(F_z(f)\) must represent one of the four rational square classes
\[
1,\quad d_u(1+uz),\quad d_v(1+vz),\quad d_u d_v(1+uz)(1+vz).
\]
The geometry and integral model are detailed in the [two-height reduction](UniformAffine.md). A reference for the form of Siegel's theorem used here is [Corvaja and Zannier, introduction](https://annals.math.princeton.edu/2004/160-2/p09).

For infinitely many coefficients \(D=uvd_ud_v\) must be nonsquare. Indeed
\[
(2uvc+u+v)^2-4D(PQ)^2=(v-u)^2.
\]
If \(D\) were square, factorization of the fixed nonzero right-hand side into two integers would give only finitely many \(c\). In particular the leading coefficient of the double twist represents a nonsquare in \(\mathbb Q^\times/\mathbb Q^{\times2}\).

Set \(A=1+af,\ B=1+bf,\ H=1+zf\). The first two factors have no common root. A common root of \(A,H\) must be \(z=a\), and a common root of \(B,H\) must be \(z=b\). Thus all odd-multiplicity roots of any factor must lie among the twist roots and \(a,b\). This also rules out additional nonreal odd-multiplicity roots. Since \(H(0)=1\), sign changes on the positive and negative half-lines count its odd real roots modulo two.

## Even positive degrees

When \(\deg f\) is positive and even, \(\deg(ABH)=3\deg f+1\) is odd. Exactly one negative twist root \(t\in\{r,s\}\) occurs. The polynomial \(H\) has odd degree and positive leading coefficient, so it has a negative odd-multiplicity root between \(-\infty\) and 0. It must be \(t\). At that root \(f(t)=-1/t>0\), and hence \(A(t),B(t)>0\). It follows that \(A\) can have an odd-multiplicity root only at \(a\), and \(B\) only at \(b\). Their degrees are even, so neither has such a root. Over the algebraic closure both are squares up to a scalar. In \(bA-aB=b-a\), factor the difference of the resulting two squares. Both polynomial factors must be constant, forcing \(f\) constant. This excludes every positive even degree.

## Odd degrees and the double twist

Here \(H\) has positive leading coefficient and even degree. Only the untwisted and double-twist classes have the required total degree parity. For the double twist the odd roots of \(ABH\) are exactly \(r,s\).

The negative odd roots of \(H\) are either both \(r,s\), or neither, since \(H(-\infty)>0\) and \(H(0)>0\). If both occur then \(A,B\) are positive at both roots, as above. The odd-degree polynomial \(A\) can now have an odd root only at \(a\); its positive leading coefficient gives \(A(z)\le0\) for every real \(z<a\). This contradicts \(A(r)=1+au>0\).

With no negative odd roots, the positive odd roots of \(H\) are either both \(a,b\), or neither. In the first case write \(H=L(z-a)(z-b)T(z)^2\) with monic \(T\in\mathbb Q[z]\). Its value at 0 makes \(abL\) a rational square. Then the leading coefficient \(abL^3\) of \(ABH\) is also a rational square. This contradicts the nonsquare leading class \(D\) of the double twist.

In the last case \(H\) has no odd roots, so \(H(0)=1\) makes it a square over \(\mathbb Q[z]\). At \(r\), one of \(A,B\) must vanish. For its coefficient \(q\in\{a,b\}\), this gives \(H(r)=1+1/(qu)\). If this were a rational square then \(qu(qu+1)\) would be an integer square, strictly between \((qu)^2\) and \((qu+1)^2\). This eliminates the double twist at every odd degree.

The untwisted case is the [polynomial-section classification on the original line](UniformAffine.md). Its complete polynomial list is \(-1/a,-1/b,0,(z-a-b)/(ab)\). The positivity requirement leaves the last expression. For constant positive \(f\), the single finite odd root of \(F_z(f)\) is \(-1/f\), forcing \(f=u\) or \(v\).

The theorem concerns formulas rational in \(c\). A formula involving a marked square root can depend on the choice of a point above \(c\) on the Pell conic. Individual curves can also have further positive integer inputs.
