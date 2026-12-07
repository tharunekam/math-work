# All recurring rational inputs with two prescribed marks

The earlier W122 [full two-mark classification](../../../../fixed-pair-sections/CompleteTwoMarkClassification.md) proves the coefficient-line result inside a stronger theorem on the Pell conic. It also treats two possible simple-pole sections in the radical field. The proof here is an independent argument for the rational subfield. The 705-family arithmetic census and its 2,942 explicit regular progressions determine which individual rectangles realize the moving input.

**Theorem.** Fix any positive integers \(a<b\) and \(h<k\). Suppose \(H(c)\in\mathbb Q(c)\) is a single rational function such that infinitely many positive integers \(c>b\) give three positive integral marked inputs \(h,k,H(c)\) on \((a,b,c)\). The three inputs may coincide. Then
\[
 H=h,\qquad H=k,\qquad\text{or}\qquad H=R=\frac{c-a-b}{ab}.
\]
Here \(x\) is marked when \((1+ax)(1+bx)(1+cx)\) is a square. The regular formula \(R\) works whenever \(c>a+b\) and \(c\equiv a+b\bmod ab\). The hypotheses impose no smoothness, coefficient or degree bound. In particular a fourth distinct positive mark occurring infinitely often for fixed \(a,b,h,k\) cannot be supplied by another fixed rational function of \(c\).

We prove the theorem using the two negative branch values \(r=-1/h<s=-1/k\). The explicit 705 families and 2,942 regular progressions of RecurringInputsThroughDegreeTwo.md provide positive examples with unbounded coefficients.

## The ramification restriction

Write \(d_i=\operatorname{sf}((1+ai)(1+bi))\) for \(i=h,k\). The two marks give \(1+hc=d_hu^2\) and \(1+kc=d_kv^2\), a smooth affine conic with coordinate \(c\) a polynomial in \(u\). Over an algebraic closure it covers the \(c\)-line with degree four, unramified outside \(r,s,\infty\). Polynomial division shows that a rational formula taking integral values infinitely often on integral parameters is a polynomial: its proper fractional remainder tends to zero and is in a fixed discrete lattice at the relevant parameters after subtracting its polynomial part.

Put \(F=(1+aH)(1+bH)(1+cH)\). Every odd finite root of \(F\) lies in \(\{r,s\}\). Indeed any other odd root gives four ramification points of the double cover \(y^2=F(c)\) of the conic. It is geometrically connected (there is ramification) and its smooth completion has genus at least one by Riemann–Hurwitz. Its integral points are finite by Siegel. Clearing fixed denominators gives the required integral coordinates at every specialization; the affine curve omits points above infinity. This contradicts recurrence. In particular \(F\) is nonnegative for \(c>0\): its leading coefficient is positive, and any zero there has even multiplicity.

Constant \(H>0\) gives the lone odd root \(-1/H\), so only \(h\) and \(k\) occur. A nonconstant recurrent \(H\) has positive leading coefficient. Let
\[
 A=1+aH,\quad B=1+bH,\quad G=1+cH.
\]
The first two factors are coprime. An odd root of \(A\) outside \(r,s\) can cancel only with \(G\), and at that root \(G=1-c/a\). Thus the only possibility is the positive root \(a\). Likewise the only possible outside odd root of \(B\) is \(b\). The positive odd roots of \(G\) must agree with these positive odd roots of \(A B\). Since \(G(0)=1\) and \(G\) is positive at positive infinity, their number is even. There are therefore two cases.

## Both positive odd roots occur

The equalities \(H(a)=-1/a,\ H(b)=-1/b\) give
\[
 H=R+\frac{(c-a)(c-b)}{ab}\,W
\]
for a polynomial \(W\). For \(W=0\) we have the stated regular input. Otherwise its leading coefficient is positive. Removing a positive constant and the square \((c-a)^2(c-b)^2\) from \(F\) leaves the product of the three polynomials
\[
 J_t=1+(c-t)W(c),\qquad t=0,a,b.
\]
These are pairwise coprime, since the difference of two is a nonzero constant times \(W\), and \(J_t=1\) at a zero of \(W\). All their odd roots are confined to the two negative points. If their common degree is odd, three coprime odd-degree polynomials give at least three different odd roots. If their common degree is even, each nonsquare polynomial up to constant consumes at least two odd roots. At least two \(J_t\) are therefore real polynomial squares (positive leading coefficients).

Choose two square shifts \(t_1<t_2\), and put \(v=(2c-t_1-t_2)/(t_2-t_1)\), \(Z=(t_2-t_1)W/2\). Thus \(J_{t_1}=1+(v+1)Z=P^2,\ J_{t_2}=1+(v-1)Z=Q^2\). We have
\[
 (v+1)Q^2-(v-1)P^2=2.
\]
In \(\mathbb R[z,z^{-1}]\) set \(v=(z^2+z^{-2})/2,\ w=(z+z^{-1})/2,\ u=(z-z^{-1})/2\). Then \((wQ+uP)(wQ-uP)=1\). The factors are exchanged by \(z\mapsto z^{-1}\), and \(z\mapsto-z\) negates each. Hence the first factor is \(\pm z^j\) for odd integer \(j\). On \(v=\cos\theta,\ 0<\theta<\pi\), the two squares have roots as prescribed by
\[
 P^2=\frac{\sin^2(j\theta/2)}{\sin^2(\theta/2)},\qquad
 Q^2=\frac{\cos^2(j\theta/2)}{\cos^2(\theta/2)}.
\]
The case \(|j|=1\) gives \(W=0\). Otherwise both \(P\) and \(Q\) have a root strictly between the chosen shifts, at \(\theta=2\pi/|j|\) and \(\theta=\pi/|j|\) respectively.

Let \(v_3\) be the coordinate of the remaining shift. If \(v_3<-1\), at a root of \(P\) the remaining \(J\) has value \((1+v_3)/(1+v)<0\). If \(v_3>1\), at a root of \(Q\) it has value \((1-v_3)/(1-v)<0\). These are interior points of a positive \(c\)-interval. By continuity there is a neighboring point with both squares nonzero and product negative, contrary to the ramification restriction. If the third shift lies strictly between the other two, its \(J\) is a strict convex combination of their squares and positive on the entire real line, since they have no common zero. With odd roots permitted only at the two real negative points, it too must be a square. Choosing the two smallest shifts now gives the already excluded outside case. Thus the sole formula in this case is \(R\).

## No positive odd root occurs

For even-degree \(H\), both \(A,B\) have even degree. They cannot both be squares up to positive constants: \(bA-aB=b-a\) would express a nonzero constant as a product of the sum and difference of two nonconstant real polynomials with squares \(bA,aB\). If one has odd roots, its odd roots must therefore be both \(r,s\). At each such point \(G\) is nonzero, because \(1-c/a\) and \(1-c/b\) are positive there. But \(G\) has odd degree and needs an odd zero. Every other root is excluded by the ramification restriction and the absence of positive odd roots of \(A,B\). This settles all even degrees.

For odd-degree \(H\), each of \(A,B\) has exactly one odd root, the roots are distinct, and they exhaust \(r,s\). The odd root of \(A\) must be the smaller one: \(A\) is a positive constant times \((c-r_A)\) times a real square, and at the odd root of \(B\) its value is \(1-a/b>0\). Hence the odd roots of \(A,B\) are \(r,s\) respectively. The factor \(G\) is nonzero at both, so all its finite root multiplicities are even. It is a polynomial square; at \(c=0\) it equals one.

Now put \(v=(2c-r-s)/(s-r)\). By absorbing positive constants into polynomial squares, the identity \(bA-aB=b-a\) becomes
\[
 (v+1)P^2-(v-1)Q^2=2,\qquad
 A=\frac{b-a}{2b}(v+1)P^2,\quad B=\frac{b-a}{2a}(v-1)Q^2.
\]
The same Laurent unit calculation gives \((v+1)P^2=1+T_j(v)\), where \(T_j\) is a Chebyshev polynomial and \(j=\deg H>0\) is odd. Consequently
\[
 H=\alpha T_j(v)-\beta,\qquad \alpha=\frac{b-a}{2ab},\quad \beta=\frac{a+b}{2ab}.
\]

For \(j\ge5\) make the new substitution \(v=(z+z^{-1})/2\). Let \(t=-(r+s)/(s-r)=(k+h)/(k-h)>1\), so \(c=(s-r)(z+z^{-1}-2t)/4\). Writing \(G=S(c)^2\), the polynomial \(P_*(z)=z^{(j+1)/2}S(c(z))\) is reciprocal of degree \(j+1\) with nonzero constant term, and
\[
 P_*^2=\frac{\alpha(s-r)}8(1-2tz+z^2)(1-2\beta z^j/\alpha+z^{2j})+z^{j+1}.
\]
After division by \(P_*(0)\), its Taylor coefficients through degree \(j-1\) coincide with those of \(f(z)=\sqrt{1-2tz+z^2}\) with \(f(0)=1\). Reciprocity demands \([z^2]f=[z^{j-1}]f\). Instead these coefficients strictly decrease from degree two onwards. Indeed
\[
 f=(1-z)\sqrt{1-\frac{2(t-1)z}{(1-z)^2}}.
\]
Writing \(\sqrt{1-u}=1-\sum_{\ell\ge1}b_\ell u^\ell\) gives \(b_\ell>0\). For \(n\ge2\), the negative of \([z^n]f\) is
\[
 \sum_{\ell=1}^{n} b_\ell [2(t-1)]^\ell {n+\ell-2\choose 2\ell-2}.
\]
Each summand is nondecreasing in \(n\), the \(\ell=2\) term increases strictly, and the new term is positive. This excludes every odd \(j\ge5\).

For \(j=1\), the affine formula at the two branch points gives slope \(A_1=hk(b-a)/(ab(k-h))\) and intercept \(B_1=(bh-ak)/(ab(k-h))\). The square \(G\) would require \(B_1^2=4A_1\), whereas \(B_1^2<A_1\) by the strict elementary inequality in RecurringInputsThroughDegreeTwo.md.

For \(j=3\), write \(R_0=1/h,\ S_0=1/k,\ m=(R_0+S_0)/2,\ \delta=(R_0-S_0)/2\). Then \(v=(c+m)/\delta\). If \(L\) is the leading coefficient of \(H\), the cubic \(T_3(v)=4v^3-3v\) gives the coefficients of \(c^2,c\) as \(3mL,\ (3m^2-3\delta^2/4)L\). Write the square \(G=(u c^2+w c+1)^2\), changing its square-root sign if necessary. Comparing the three highest coefficients gives
\[
 L=u^2,\quad w/u=3m/2,\quad 2/u=3(m^2-\delta^2)/4=3/(4hk).
\]
Hence \(u=8hk/3,\ w=2(h+k)\). At \(c=-1/k\) this makes \(G=(-1+2h/(3k))^2<1\). Its actual value is \(1+1/(bk)>1\), since \(H(-1/k)=-1/b\). This contradiction closes the last cubic case and finishes the theorem.

The companion exact verifier checks the square factorizations, both Chebyshev identities, the reciprocal-square truncation, its coefficient formula, and the two low-degree obstructions on fixed rational examples. Those arithmetic controls complement the proof for unbounded degrees and parameters.
