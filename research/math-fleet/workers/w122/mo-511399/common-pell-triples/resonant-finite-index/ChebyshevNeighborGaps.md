# A uniform square gap and the three cover genera

For every odd integer \(h\ge3\) and every admissible integral parameter \(T\) of the resonant family, the quotient at the largest two-torsion root has exactly one rational nonzero two-torsion point. Over the parameter line, the double covers testing the smallest and largest roots have genera \(2h-1\) and \(2h-3\). The four-sheeted cover of three-torsion lines has genus \(6h-1\).

Use the notation of [IsolatedSplitVertices.md](IsolatedSplitVertices.md). Thus \(m=h^2,\ k=(m-1)/2,\ g=2hk,\ \gamma=h/k,\ n=(h+1)/2,\ N=2k^2A-1=2mB+1\). The shifted cubic has roots \(0,p,q\) with \(p=(B-A)C\), \(q=B(C-A)\), \(q-p=A(C-B)\). The admissible parameters give positive integers \(A<B<C\). The largest-root quotient splits exactly when \(AB(C-A)(C-B)\) is square.

## The strict integer gap

The cited paper proves the \(h=3\) assertion at every admissible input. For \(h\ge5\) we have \(k\ge12,\ \gamma\le5/12,\ N\ge2k^2-1\ge287\). Let \(U_i,T_i\) denote the Chebyshev polynomials of the second and first kinds, respectively. Set
\[
 S=\sqrt{N^2-1},\quad v=N+S,\quad W=2C-A-B,\quad H=4mk^2 W.
\]
The identities \(P_0=1,\ P_1=(1-\gamma)N-\gamma,\ P_j=2NP_{j-1}-P_{j-2}\) and \(2mC=(\gamma^2-1)(N+1)+2P_nP_{n-1}\) give
\[
 2mW=4P_nP_{n-1}+(\gamma^2-3)N+\gamma^2-1,\qquad
 2P_j=(1-\gamma)U_j-2\gamma U_{j-1}-(1+\gamma)U_{j-2}
\]
for \(j\ge2\), with argument \(N\). In the product use \(U_rU_s=U_{r+s}+U_{r+s-2}+\cdots+U_{|r-s|}\), which follows by multiplying the finite geometric sums for \(U_i((v+v^{-1})/2)\). We obtain \(H=\sum_{j=0}^h c_j U_j(N)\) with integral coefficients. In the constant term, only matched indices from the two factors contribute, yielding
\[
 c_0=10h^2-2k^2,\qquad -2k^2<c_0\le -k^2/4,\qquad |c_j|\le20k^2.
\]
Indeed \(10\gamma^2\le250/144<7/4\). In the product the sum of the absolute coefficients of the three-term factor \(2kP_i\) is \(2k+2h\). Each product contributes at most once to a fixed \(U_j\). The remaining constant or linear term contributes at most \(3k^2\), so \(2(2k+2h)^2+3k^2<20k^2\).

The integer \(L=\sum c_j T_{j+1}(N)\) satisfies \(L-SH=\sum c_j v^{-(j+1)}\). This follows from \(S U_j=T_{j+1}-v^{-(j+1)}\). Write \(Y=\sqrt{AB(C-A)(C-B)}>0\); the identity \(S^2=g^2 AB\) gives
\[
 L-8mgk^2Y=\frac{c_0}{v}+\sum_{j=1}^h c_j v^{-(j+1)}
 +\frac{4mk^2S(B-A)^2}{W+\sqrt{W^2-(B-A)^2}} .
\]
Since \(P_1\ge N/2\ge1\), the recurrence yields \(P_i\ge N^i/2\) for every \(i\ge1\), by \(P_{i+1}\ge N P_i\) from \(P_i\ge P_{i-1}\ge0\). Hence \(2mW\ge N^h-3N-1\ge 99N^h/100\). The positive last term is at most \((200/99) k^2 N^{3-h}< (203/100)k^2/N^2\), using \(0<B-A<N/(2m)\). The absolute value of the middle sum is at most \(20k^2/[v(v-1)]\).

Here \(2N-1<v<2N\). Relative to \(k^2/v\) the last two bounds sum to less than \(20/(2N-2)+(406/100)/N<1/4\). This makes the displayed difference negative. Its absolute value is strictly less than \((2+20/(v-1))k^2/v<1\), since \(2k^2\le N+1\) and \(N\ge287\). Thus \(L<8mgk^2Y<L+1\), ruling out integral \(Y\). A rational square root of the integer radicand would be integral.

## The branch points

The following root counts hold for every odd \(h\ge3\). Use \(N=\cos\theta,\ 0<\theta<\pi,\ d=\gamma\cot(\theta/2)\) on the interior real interval. At \(N=1\), \(A=1/k^2,\ B=0,\ C=A\), by substituting \(P_j=1-2j\gamma\). At \(N=-1\), \(A=0,\ B=C=-1/m\), by \(P_j=(-1)^j\). At the unique \(B=A>0\) one has \(N_*>1\) and \(C<0\), as proved in the cited paper by the diagonal recurrence \(P_j=Q_j=(N_*-gA)^j\). All three polynomials \(C,C-A,C-B\) have degree \(h\) with positive leading coefficient in \(N\).

Put \(\Phi=h\theta/2+2\arctan d\). Then
\[
 2mC=-2(1+d^2)\sin(h\theta/2)\sin\Phi,\qquad
 \Phi'=h/2-\gamma/(\sin^2(\theta/2)+\gamma^2\cos^2(\theta/2))>0,
\]
where \(h/2-1/\gamma=1/(2h)>0\). The first sine contributes \((h-1)/2\) interior simple zeros, and \(\Phi\) increases from \(\pi\) to \(h\pi/2\), contributing \((h-3)/2\) more. They are disjoint since its extra phase is strictly between 0 and \(\pi\). The signs at \(1,N_*,+\infty\) force two further distinct roots. These \(h\) roots exhaust the degree and are simple.

For the other two polynomials take \(\Psi=h\theta+2\arctan d\), increasing from \(\pi\) to \(h\pi\). The formulas are
\[
 2m(C-A)=(1+d^2)\cos\Psi-(1-Nd^2),\qquad
 2m(C-B)=(1+d^2)\cos\Psi-(N-d^2).
\]
Both subtracted expressions lie strictly between \(-(1+d^2)\) and \(1+d^2\) for \(-1<N<1\). Thus at \(\Psi=j\pi,\ 2\le j\le h-1\), both have sign \((-1)^j\). This gives \(h-3\) distinct open-interval roots for each, including zero such intervals at \(h=3\). For \(C-A\), its value at \(N=-1\) is negative and the last sign at \(j=h-1\) is positive, supplying another root. The root at \(N=1\) and one at \(N>N_*\) bring the count to \(h\). For \(C-B\), its endpoint root \(N=-1\) and opposite signs at \(1,N_*,+\infty\) give three further roots. Each polynomial thus has \(h\) simple real roots, all \(N\ge-1\).

The sets of zeros of \(p,q,q-p\) are pairwise disjoint. Indeed \(A,B\) have distinct roots \(-1,1\) with the endpoint values just obtained. At \(B=A\), \(C<0<A\), and equality between any two of \(C,C-A,C-B\) at a zero would require \(A=0,B=0\) or \(A=B\), respectively, with incompatible values. The only repeated factors *within* these three polynomials are the double root of \(q=B(C-A)\) at \(N=1\) and the double root of \(q-p=A(C-B)\) at \(N=-1\). Each listed root of \(N\) pulls back to two distinct \(T\) values because \(T^2=1+m(N+1)/(2k^2)\ge1\). The degree and nonzero leading terms also give \(\lambda=p/q\) unramified as a three-line local system at infinity, since \(\lambda(\infty)\) is not a Legendre cusp.

It follows that \(pq\) and \(q(q-p)\) have exactly \(4h\) and \(4h-4\) odd-order zeros in the \(T\)-line. Their polynomial degrees are even, so neither branches at infinity. Riemann–Hurwitz gives the double-cover genera. For the three-line cover, the connected degree-four Legendre cover has inertia a three-cycle at \(0,1,\infty\) and is étale elsewhere. At zero this follows from the order-three branch and the simple branch on the explicit division quartic in the cited paper. Permuting branch roots identifies the cycle types at the other two cusps. The pullback degree-four cover in \(T\) is geometrically connected by the earlier simple-zero argument. All its \(2h+2,\ 2h,\ 2h\) distinct preimages of the three cusps have multiplicity one or two, so the inertia index remains three. Its Riemann–Hurwitz formula is \(2g-2=-8+2(6h+2)\), giving \(g=6h-1\).

The verifier recomputes the Chebyshev coefficients at every odd order from 5 through 501 and checks the exact consecutive-square inequality in the 248 admissible cases with \(5\le h\le51,\ 1\le T\le50000\). The previously published 1,235 height-three controls and its all-parameter polynomial gap complete the lowest order. The uniform estimates above cover every larger odd order and unbounded integral parameters.

~~~sh
node verify-chebyshev-neighbor-gaps.mjs
~~~

The W122 group developed the resonant family. W100 derived the square gap and exact genera; the project team independently checked the coefficient and remainder estimates.
