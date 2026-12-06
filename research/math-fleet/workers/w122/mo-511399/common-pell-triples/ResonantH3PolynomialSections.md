# All polynomial abscissas in the marked rational span at h=3

For the resonant family with \(h=3\), put \(t=(64T^2-208)/9\). Its coefficients simplify to
\[
 A=(t+16)/64,\qquad E=(t+12)/36,\qquad
 C=(t+15)(t^2+15t+48)/576.
\]
The full list of polynomial abscissas of rational points over \(\mathbb Q(T)\) in the rational span of the three marked sections modulo torsion is
\[
 \boxed{0,\quad 9,\quad t,\quad 4(t+2),\quad (t+6)(t+8)(t+14)} .
\]
Without any group condition, the first four entries are the complete list of polynomial abscissas of degree at most three. Odd degrees are impossible. The higher-degree classification above concerns the marked rational span.

The adjacent abscissas are \(V=t,\ U=(t+6)(t+8)(t+14)\). Their scaled geometric mean satisfies \(W=gw=(t+2)(t+12)\) and \(W^2=UV+576\). The regular abscissa is \(W/(9E)=4(t+2)\). These identities follow from \(N=(t+14)/2,\ g=24,\ U=4N(Nt+24)\). They give the displayed four positive-abscissa sections at large \(T\), along with the point at zero. The rationality of the fixed height \(9\) uses \(T\).

## A quadratic abscissa must be even in T

Let \(X=x_2T^2+x_1T+x_0\), \(x_2\ne0\), with \((1+AX)(1+EX)(1+CX)\) a square in \(\mathbb Q(T)\). This product is a polynomial, so all its root multiplicities over \(\overline{\mathbb Q}\) are even. If a root of \(f_A=1+AX\) has odd multiplicity, at that root either \(E=A\) or \(C=A\), as \(X\ne0\). The corresponding assertion holds for \(f_E\).

Over \(\mathbb Q[t]\) the relevant differences, up to nonzero constants, are
\[
 A-E\sim 7t+48,\quad C-A\sim(t+12)(t^2+18t+48),\quad
 C-E\sim(t+16)(t+3)(t+11).
\]
After substituting \(t=(64T^2-208)/9\), the rational linear factors allowed for the odd part of \(f_A\) are \(T\pm5/4\). The other allowed irreducibles are even polynomials, the quadratic \(7T^2-16\) and the quartic \((64T^2-127)^2-2673\). To check quartic irreducibility, its candidate \(64T^2\) values are \(127\pm9\sqrt{33}\), of norm \(116^2\). If either were a square in \(\mathbb Q(\sqrt{33})\), its rational part in a square root would have square \((127\pm116)/2\), but the two possibilities \(243/2,11/2\) are not rational squares. Neither candidate lies in \(\mathbb Q\), so the resulting quartic is irreducible. For \(f_E\) the linear factors are \(T\pm1\); the other candidates are the even irreducibles \(7T^2-16,\ 64T^2-181,\ 64T^2-109\).

Each \(f_i\) has degree four, so its squarefree part has even degree. It therefore selects both of the indicated linear factors or neither. Consequently the squarefree part of each \(f_i\) is even. Suppose \(x_1\ne0\) and write \(D=a_0(T^2-\tau^2)\) for \(A\) or \(E\). The odd part of \(1+DX\) is \(a_0x_1 T(T^2-\tau^2)\). A degree-four squarefree part would make the whole polynomial even. A degree-two squarefree part would multiply the square of a linear polynomial, forcing the squarefree part itself to be proportional to \(T^2-\tau^2\) by comparing odd terms. This is impossible because \(1+DX=1\) at the two roots of \(D\). Thus each \(1+DX\) is a constant times a polynomial square. Evaluating at the rational point \(T=\tau\) shows that constant is itself a rational square.

Write \(1+DX=Y^2\). The odd terms force \(Y=k(T^2-\tau^2)+bT\), and evaluation at \(\tau\) gives \(b^2\tau^2=1\). Dividing out \(D\), the coefficients of \(X\) satisfy
\[
  x_1^2/x_2=4/(a_0\tau^2).
\]
For \(A=(T^2-1)/9\) this is 36, whereas for \(E=(16T^2-25)/81\) it is \(324/25\). This contradiction proves \(x_1=0\). Odd-degree polynomial abscissas are impossible: on one of the two real tails a polynomial of odd degree tends to \(-\infty\) while \(A,E,C\) all tend to \(+\infty\).

## The two linear sections in t

Write the even quadratic as \(X=r(t+w)\), with positive \(r\in\mathbb Q\) and \(w\in\mathbb Q\). Every polynomial square in \(\mathbb Q(T)\) lying in \(\mathbb Q[t]\) is either a square in \(\mathbb Q(t)\) or \(9t+208\) times such a square. This follows by writing \(\mathbb Q(T)=\mathbb Q(t)(\sqrt{9t+208})\) and comparing conjugates. The product at \(X\) has degree eight in \(t\). Its degree parity rules out the latter option. Its leading coefficient is \(r^3/1152^2\), so \(r\) is a rational square. Set \(s=1/r\). After removing this square leading factor we must make \(fgk\) a square, where
\[
 f=(t+16)(t+w)+64s,\quad g=(t+12)(t+w)+36s,\quad
 k=(t+15)(t^2+15t+48)(t+w)+576s.
\]

* If \(f,g\) are separable and coprime, the quartic \(k\) is exactly \(fg\) by degree and monicity. In the variable \(u=t+w\), its cubic coefficient gives \(30-3w=28-2w\), and its constant gives \(576s=2304s^2\). Thus \(w=2,r=4\), the regular section.
* If both are repeated quadratics, \((16-w)^2=256s,\ (12-w)^2=144s\). These give \((w,r)=(0,1)\), the adjacent section \(t\), or \((96/7,49)\). In the latter case at \(t=1\) we have \(1+CX=11545/9\), which is nonsquare. The other two factors are rational squares there.
* If only \(f\) is repeated, then \(g\) divides \(k\). Its two roots must be among \(-16,-3,-11\) from \(C-E\). The pairs give \((w,s)=(7,-1),(15,-1/9),(2,1/4)\), respectively. Only the third has \(s>0\) and its \(f\) is separable. If only \(g\) is repeated, \(f\) divides \(k\). The only monic rational quadratic divisor of \((t+12)(t^2+18t+48)\) is the irreducible quadratic \(t^2+18t+48\). Comparing with \(f\) gives \(w=2,r=4\), for which \(g\) is separable.
* If \(f,g\) are both separable and share a root, it is \(-48/7\) from \(A=E\). They cannot share both roots since their difference has degree one. The other \(f\)-root is rational and must satisfy \(C=A\), hence it is \(-12\). Comparison of the two coefficients of \(f\) yields \(w=20/7,\ s=4/7\). This contradicts \(r\) a rational square.

Thus the only quadratic \(X\) over \(\mathbb Q[T]\) are \(t\) and \(4(t+2)\), without a subgroup assumption. The full list of constant abscissas \(0,9\), and the marked-span result that the only degree-six abscissa is \(U\) while all other nonconstant possibilities have degree two, are proved in ResonantGenericRankAndCharts.md. Combining the statements proves the claim. This is a function-field classification; it places no exhaustive claim on integral inputs of an individual rational specialization.

The companion verifier checks the section, root-difference and exceptional-case identities over the integers. W122 supplied the underlying marked Pell construction. W100 derived the square-height resonant family, the generic degree restriction, and this complete degree-two classification.
