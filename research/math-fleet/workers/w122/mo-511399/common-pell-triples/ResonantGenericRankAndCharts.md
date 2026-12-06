# Generic rank, the sole positive constant section, and the regular input

Use the resonant family of ResonantSquareHeight.md. Fix an odd \(h\ge3\) and write \(H=h^2,\ B=(H-1)/2,\ g=h(H-1),\ j=-(h+1)/2\). The coefficient functions
\[
 A=(T^2-1)/H,\quad E=(B^2A-1)/H,\quad a=gA,\quad b=gE,\quad N=1+2HE
\]
and the Pell matrix define \(u=u_j,\ v=u_{j+1},\ w=Nu+P_jQ_j,\ C=(a+b+2(N+1)w)/g\). All are rational functions over \(\mathbb Q(T)\). The recurrence for the \(u_s\) in fact makes the apparent denominator \(a\) removable at \(A=0\). The cubic is \(F_T(x)=(1+Ax)(1+Ex)(1+Cx)\).

## Rank at least three for every fixed odd h

The point at zero \(P_0=(0,1)\), the fixed point \(P_H\) at \(H\), and the adjacent point \(U\) at \(gu\) are independent over \(\mathbb Q(T)\). This also makes \(P_0,P_H,L\) independent for the signed rational half \(2L=U+P_0\) constructed in ResonantMarkedGroup.md. For each fixed \(h\), all but finitely many rational values of \(T\) giving a smooth fiber therefore have rank at least three.

To prove independence, specialize to real \(T\to+\infty\). The ratios \(A/T^2,E/T^2\) tend to positive constants and \(\sqrt{E/A}\to B/h>1\). Put \(\lambda=N+\sqrt{ab}\), with \(\lambda\asymp T^2\), and \(r=(h+1)/2\). Diagonalizing the Pell matrix gives
\[
 2P_{-r}=(1-\sqrt{A/E})\lambda^r+
           (1+\sqrt{A/E})\lambda^{-r}.
\]
Thus \(u_{-r}\asymp T^{4r-2}=T^{2h}\), \(u_{-r+1}\asymp T^{2h-4}\), and \(w=+\sqrt{uv+1}\asymp T^{2h-2}\). In particular \(C=(u+v+2w)/g\asymp T^{2h}\). The abscissas of \(U,2P_0,P_H\) have three distinct growth orders \(T^{2h},T^{2h-4},1\), because the tangent at zero gives
\[
 x(2P_0)=\frac{(C-A-E)^2-4AE}{4AEC}.
\]

Use the real monic chart \(Y^2=(x+1/A)(x+1/E)(x+1/C)\), dividing ordinates by \(\sqrt{AEC}\). On the identity component a signed real logarithm at positive abscissa \(x\) has absolute value
\[
 \ell_T(x)=\frac12\int_x^\infty
 \frac{dz}{\sqrt{(z+1/A)(z+1/E)(z+1/C)}}.
\]
For any of the three positive abscissas the integrand is uniformly \(z^{-3/2}(1+O_h(T^{-2}/z))\) on \(z\ge x\). The three log magnitudes consequently have orders \(T^{-h},T^{2-h},1\), respectively. Their signs are fixed for large \(T\), as their ordinates are nonzero rational functions there. The real period is bounded below by a positive constant times \(T\), by integrating on \([T^{-2},2T^{-2}]\). A fixed integral relation would make the bounded signed sum of logs a period multiple for all sufficiently large \(T\). This multiple must be zero. Successively comparing the largest remaining orders kills all three coefficients. Independence of \(2P_0,U,P_H\) implies independence of \(P_0,U,P_H\).

The \(j\)-function is nonconstant. Indeed at \(T=(H+1)/(H-1)\) we have \(E=0,A=1/B^2\) and \(N=1\). Here the matrix gives \(P_j=1+ja=-(h+1)/(h-1), Q_j=1,\ u=(h+1)/(h-1)\), hence \(w=0,C=A\). Exactly two of the three monic roots \(-EC,-AC,-AE\) coincide while the third differs, giving a pole of \(j\) by the Legendre formula. The stated fiber consequence follows from Silverman's specialization theorem. The finite exceptional set can depend on \(h\). [Silverman, Heights and the specialization map for families of abelian varieties, 1983](https://doi.org/10.1515/crll.1983.342.197) · [Statement of the rank specialization consequence](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D5F0B5DA1AA13722810E85F630672867/S0004972724001175a.pdf)

## Exactly one positive constant rational square input

For every fixed odd \(h\ge3\) and rational \(x_0>0\),
\[
 F_T(x_0)\in\mathbb Q(T)^2\qquad\Longleftrightarrow\qquad x_0=H .
\]
The fixed point supplies \(x_0=H\). Otherwise the zeros \(T^2=1-H/x_0\) of the first factor are simple over \(\overline{\mathbb Q}\). At either zero \(A=-1/x_0\) and \(E<A<0\). Put \(a'=-a,\ b'=-b,\ N'=-N=1+2B^2/x_0\). The original matrix is minus the positive Pell matrix for \(a',b',N'\). Its coordinates differ only by simultaneous sign at each index. In particular \(u_s=-u_s'\) and \(w=w'\). Here
\[
 b'-a'=g[(B^2/H-1)/x_0+1/H]>g/H>2,
\]
so \(u'_{-1}=a'+b'-2N'>0\). Its recurrence and \(j\le-2\) give \(u'_j>2(a'+b')\), then \(w'=(u'_j+u'_{j+1}-a'-b')/(2N')>0\). Consequently \(gC=-a'-b'-2(N'-1)w'<a=gA\). Both remaining factors are nonzero at the simple zero of the first. The product has odd order there and cannot be a square.

In fact the only constant rational abscissas are \(0,H\). At a fixed negative \(x_0\) the product is negative for sufficiently large real \(T\), and \(F_T(0)=1\).

There is a degree restriction on every other polynomial abscissa in the rational span of the three known independent sections. Let \(P\) be a point in this span modulo torsion, with nonconstant \(x(P)\in\mathbb Q[T]\). Its leading coefficient at \(+\infty\) is positive since sufficiently negative abscissas lie below all three roots. Write \(nP=aP_H+b(2P_0)+cU\) after clearing denominators and torsion. Both sides have bounded logarithms at large \(T\), so they agree as real numbers after fixing continuous signs, by the diverging period. As \(\ell_T(x(P))\to0\), the order-one term forces \(a=0\). For \(b\ne0\) the leading log has order \(T^{2-h}\), giving \(\deg x(P)=2h-4\). For \(b=0\) one necessarily has \(c\ne0\) and the leading order \(T^{-h}\) gives \(\deg x(P)=2h\). A torsion section alone cannot have this growing abscissa: its nonzero logarithm tends to zero while a bounded positive multiple must be a period. Thus these two degrees exhaust the possibilities inside the indicated rational span. Both occur, by the two adjacent polynomial inputs.

In fact the degree-\(2h\) case consists only of \(x(U)\). More generally, on any given rational line in this span modulo torsion there is at most one nonconstant polynomial abscissa. Suppose two such points have positive polynomial abscissas \(X_1,X_2\to+\infty\), and \(\ell_T(X_1)=r\ell_T(X_2)\) for a fixed positive rational \(r\) after signs. Put \(\sigma=1/A+1/E+1/C\asymp T^{-2}\). Integrating one more term of the positive-root expansion gives
\[
 \ell_T(X)=X^{-1/2}-\frac{\sigma}{6}X^{-3/2}
          +O(\sigma^2 X^{-5/2}),\qquad
 \ell_T(X)^{-2}=X+\frac{\sigma}{3}+O(\sigma^2/X).
\]
Therefore
\[
 X_1-r^{-2}X_2=(r^{-2}-1)\sigma/3+O(\sigma^2/X_2).
\]
The polynomial on the left tends to zero, hence vanishes identically. The nonzero leading order on the right then forces \(r=1\), and the two abscissas coincide. For the higher degree, the preceding logarithm comparison placed the point on the rational line of \(U\), proving the assertion. In the lower degree the lines of \(V\) and of the regular point also each have their known unique polynomial abscissa. For the regular point this abscissa is indeed a polynomial: \(w\) is polynomial in \(T\) and vanishes at both distinct roots of \(E\), where the matrix specializes as above. No claim here classifies all remaining rational lines of the lower degree. The integers \(T\) for which some other fixed abscissa happens to be square are a separate specialization question.

## The regular input has a nontrivial square class on every eligible integral fiber

Let \(k=(h-1)/2,\ v=u_{-k},\ u=u_{-k-1}\), and write \(R=gw/(HE)\) for the regular positive input. Then **\(1+CR\) is nonsquare**. It equals \((1+AR)(1+ER)\) by the regular-mark identity.

First the recurrence gives
\[
 \frac{R}{gv}=
 \frac{4N^2-1+(a+b-u_{-k+1})/v}{N(N-1)}.
\]
Since \(0\le u_{-k+1}<v\) and \((a+b)/v\le (a+b)/u_{-1}=1+2N/u_{-1}\le1+2N\), this ratio lies strictly between four and five (\(N>7\)). The universal binary-product square classification of ResonantSquareHeight.md puts any putative square on the signed \(gu_s\) orbit. The signed abscissas interlace \(u_{-s}<u_s<u_{-s-1}\) for \(s\ge1\). Indeed the first coordinates are positive; write \(2P_s=(1+\sqrt{A/E})\lambda^s+(1-\sqrt{A/E})\lambda^{-s}\). The first inequality is immediate and the second follows from \(\lambda>(\sqrt E+\sqrt A)/(\sqrt E-\sqrt A)\), which follows by factoring \(P_{-1}-1>0\). Thus the only possible positive-index candidate strictly between \(gv\) and \(gu\) is \(gu_k\).

With \(z=k\log\lambda\) its ratio to \(gv\) is
\[
 \frac{A+E+2\sqrt{AE}\coth z}{A+E-2\sqrt{AE}\coth z}.
\]
For \(h=3,5\) this exceeds \(((B/h+1)/(B/h-1))^2\ge(17/7)^2>5\), since \(\sqrt{E/A}<B/h\). For \(h\ge7\), the identity \(HE=B^2A-1\) gives \(b>9a\). Hence \(9(a+b)^2-100N^2=(b-9a)(9b-a)-100>0\). Using \(\coth z\le\coth(\log\lambda)\), the ratio is at most \((a+b+2N)/(a+b-2N)<4\). This excludes the only candidate. It also excludes full rational two-torsion in the 2-isogenous quotient at \(T_C\): the other roots in that quotient are rational exactly when \((e_C-e_A)(e_C-e_E)=AE(C-A)(C-E)=(AE)^2(1+CR)\) is square.

## Searching every rational normalization of the marked subgroup pool

The separate verifier evaluates all signed words of radius six in \(P_0,P_H,L\), modulo simultaneous negation, and their rational two-torsion translates on the 1,483 fibers of resonant-square-height.json. It includes the four known marks. It then searches for a possible common chart on the whole finite set. Moving a different branch point to infinity is covered by a two-torsion translation, already included in the pool. A decreasing chart requires an origin below all three real roots, where the monic cubic is negative, so it cannot carry a positive square value from this real point pool.

For an increasing affine chart translate the three roots to \(0<p<q\). Any new origin \(o>q\) giving positive integral coefficients and a positive integral input at \(z=N_0/d\) forces \(N_0>2qd\) and \(q(q-p)d^2<pN_0\). These are the established individual bounds in ../cremona-origins/CremonaOriginCensus.md. The verifier obtains the reduced denominator by Euclidean continued fractions, stopping whenever a convergent denominator exceeds the second strict bound: the final reduced denominator can only be larger. For each pair \(z,z'\) the two rational gcds of \(z,z'\) and of \(z-p,z'-p\) must exceed \(q\) and \(q-p\), respectively. This follows because they must be multiples of \(o\) and \(o-p\). A common chart for five points would therefore induce a five-vertex clique. The rational gcd uses the gcd of reduced numerators and lcm of denominators. On the 1,483 curves exactly 10,650 coordinates survived both individual bounds. Exactly 8,898 pairs survived the two gcd requirements. On each individual curve the six surviving edges were precisely the pairs of the four original marks; their clique is genuine. Thus on every row those four form the only possible subset of size four, and no common primitive chart of this entire radius-six point pool has five positive inputs. This bounds the finite point pools independently of any bound on the chart origin or scale. The finite computation and recorded row counts appear in verify-resonant-all-charts.cjs and resonant-all-charts.json.

W122 supplied the original marked Pell sections and the chart criteria. W100 derived the generic rank, constant-section classification, regular-input exclusion, and checked these point pools. All search bounds and the specialization quantifier above are independent of a claim about six positive inputs on other curves.
