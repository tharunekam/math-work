# Split vertices in the rational isogeny classes of the resonant family

Fix an odd integer \(h\ge3\). Except at finitely many integral parameters \(T\), the resonant elliptic curve is the only rational isomorphism class in its rational isogeny class with full rational two-torsion. For every one of the 1,483 admissible specializations with \(3\le h\le51\) odd and \(1\le T\le50000\), the assertion holds without exception. At \(h=3\), the quotient by the rightmost two-torsion root fails to split for every admissible integral \(T\).

The all-but-finitely-many assertion is qualitative for each fixed \(h\). The two finite counts and the last \(h=3\) assertion are effective. These are statements about isogeny classes. Counting integral inputs for every origin on the remaining isomorphism class is a further problem.

## The polynomial family

Put \(m=h^2,\ k=(m-1)/2,\ g=h(m-1),\ \gamma=h/k,\ n=(h+1)/2\). Define
\[
 A=(T^2-1)/m,\quad B=(k^2A-1)/m,\quad a=gA,\quad b=gB,\quad N=1+2mB.
\]
Start at \((P_0,Q_0)=(1,1)\), and iterate \((P_i,Q_i)=(NP_{i-1}-aQ_{i-1},NQ_{i-1}-bP_{i-1})\). The resonant construction sets \(u=(P_n^2-1)/a,\ w=Nu+P_nQ_n,\ gC=a+b+2(N+1)w\). On shifting the three roots, its monic elliptic curve is
\[
 E_T:\quad y^2=x(x-p)(x-q),\qquad p=(B-A)C,\quad q=B(C-A).
\]
Here \(q-p=A(C-B)\). We use nonsingular specializations, and call an integral parameter admissible when \(A,B,C\) are increasing positive integers.

The identities \(N^2-ab=1\), \(a=\gamma(N+1)\), \(b=(N-1)/\gamma\) give \(w=(P_nP_{n-1}-N)/a\) and
\[
 \gamma g C=(\gamma^2-1)(N+1)+2P_nP_{n-1}.
\]
The recurrence \(P_j=2NP_{j-1}-P_{j-2}\) starts at \(P_0=1,\ P_1=(1-\gamma)N-\gamma\). Since \(0<\gamma<1\), \(C\) has degree \(h=2n-1\) in \(N\), with nonzero leading coefficient. Thus \(p,q\) have degree \(2h+2\) in \(T\), with nonzero and unequal leading terms. In particular \(\lambda=p/q\) tends to \((k^2-m)/k^2\) at infinity, away from \(0,1,\infty\).

Write \(N=\cos\theta\) on \(0<\theta<\pi\), and \(d=\gamma\cot(\theta/2)\). The recurrence gives \(P_j=\cos(j\theta)-d\sin(j\theta)\), hence
\[
 \gamma g C=(d^2-1)+(1-d^2)\cos(h\theta)-2d\sin(h\theta)
 =2\sin(h\theta/2)\big[(d^2-1)\sin(h\theta/2)-2d\cos(h\theta/2)\big].
\]
For \(1\le j\le(h-1)/2\), \(\theta=2\pi j/h\) is a simple zero of \(C\). The second bracket is nonzero and \(dN/d\theta\ne0\). At these points \(A>0>B\) and \(q=-AB\ne0\). Each yields two distinct simple zeros in \(T\) because \(T^2=1+m(N+1)/(2k^2)>1\).

There are two additional simple zeros of \(\lambda\) when \(B=A=1/(k^2-m)\), at \(T=\pm k/\sqrt{k^2-m}\). Here \(a=b>0,\ N>1,\ r=N-a\in(0,1)\), and \(P_j=Q_j=r^j\). Substitution gives \(agC=2(N+1)(r^{2n-1}-1)<0\). Thus \(q=A(C-A)\ne0\), the linear factor \(B-A\) vanishes simply in \(T\), and these two zeros differ from the preceding ones. In all, \(\lambda(T)\) has at least \(h+1\) simple zeros and degree at most \(2h+2\).

## The three-line cover

For the Legendre cubic, an order-three line is determined by the abscissa \(v\) of its nonzero pair of opposite points. The division polynomial is
\[
 3v^4-4(1+\lambda)v^3+6\lambda v^2-\lambda^2=0 .
\]
As a quadratic in \(\lambda\) its discriminant is \(16v^3(v-1)^3\), which is not a square in \(\mathbb C(v)\). Its normalized projective curve is therefore connected, and the map to \(\lambda\) has degree four. Above \(\lambda=0\) there is one unramified branch at \(v=4/3\) and one branch of index three at \(v=0\). For the latter the discriminant has odd valuation three in \(v\). On normalization \(v\) has order two in a local uniformizer, and \(\lambda=3v^2-2v^3\pm2[v(v-1)]^{3/2}\) has order three. Quadratic twists preserve the projective action on three-torsion lines, so the same cover governs \(E_T\).

A geometric generic three-line would supply a lift of \(\lambda(T)\) to this degree-four cover. At each simple zero of \(\lambda(T)\) that lift must take the unique unramified value. There are at most \(\deg(\lambda)/4\) such zeros, by the degree of the lifted map. The bound \(h+1>(2h+2)/4\) excludes a geometric generic three-line.

At a simple zero of \(\lambda(T)\) the pulled-back cover has a three-cycle in its local monodromy. An intransitive permutation group on four elements containing a three-cycle has a singleton orbit. This would give a geometric generic line, already excluded. The normalized four-sheeted cover in the \(T\)-line is consequently geometrically irreducible. The Legendre curve is smooth at \(\lambda(\infty)\) and its three-torsion is étale there. The cover has four distinct geometric points above \(T=\infty\).

Siegel's theorem now gives finitely many integral \(T\) with rational three-isogeny, for this fixed \(h\). Explicitly take the normalization over the affine line in the cover's function field. Its finite algebra over \(\mathbb Q[T]\) spreads out over \(\mathbb Z[1/S,T]\) for a finite \(S\). Every rational point of the normalization above integral \(T\) then has \(S\)-integral affine coordinates by the monic equations of integral dependence. The four points at infinity suffice for Siegel. The finitely many singular fibers and branch parameters do not affect finiteness. [Siegel's criterion](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p09.pdf#page=1)

## The two-neighbors

For a root \(r\), the quotient by \((r,0)\) has full two-torsion precisely when the product of the differences from the other two roots is square. Indeed, in \(y^2=x(x^2+sx+t)\) the two other roots of the quotient solve \(x^2-2sx+s^2-4t=0\). The middle root has negative product on every admissible fiber. For the left root the test is \(pq\). The \(h+1\) simple zeros of \(p/q\) exhibited above all have \(q\ne0\). Thus the smooth model of \(Y^2=pq\) has at least four ramified geometric points and genus at least one. The same integral-closure argument and Siegel give finitely many admissible \(T\) with this square.

At the right root the test is \(F=q(q-p)=AB(C-A)(C-B)\). Its leading coefficient in \(T\) is a rational square since \(B/A\) tends to \(k^2/h^2\). To see that \(F\) is not a polynomial square, take a solution of \(h\theta+2\arctan d=2\pi\) in \(0<\theta<2\pi/h\). The left side tends to \(\pi\) at zero and exceeds \(2\pi\) at \(2\pi/h\). At this solution the trigonometric formula gives \(\gamma g C=2d^2>\gamma gA=d^2(1-\cos\theta)\). At \(2\pi/h\), \(C=0<A\). Thus \(C-A\) has a zero of odd multiplicity in between, where \(A>0>B\) and \(C-B\ne0\). The corresponding two \(T\)-values are unramified over this \(N\).

Let \(L(T)\in\mathbb Q[T]\) be the polynomial part of the square root of \(F\) at infinity, using its positive rational leading square root. The degree of \(F\) is even, and \(\sqrt{F(T)}-L(T)=O_h(1/|T|)\) as \(T\) tends to positive infinity. Both functions are even in \(T\). Clear a fixed square denominator for \(F\), and then a fixed denominator for \(L\). At an integral \(T\) where \(F(T)\) is a rational square, its square root has bounded denominator (the square root of the clearing square), while \(L(T)\) also has bounded denominator. Once their difference is sufficiently small it is zero. The polynomial \(F-L^2\) is nonzero, so this happens only finitely often.

## Isogeny class and exact controls

For a split \(E/\mathbb Q\), choose distinct rational two-kernels. From the quotient by the first, compose its dual with the quotient by the second. This composition has cyclic kernel of order four: the dual sends the two-torsion of its domain onto the first kernel, distinct from the second. Any rational odd-prime isogeny of \(E\) transports to the first quotient, which then has a rational cyclic isogeny of degree \(4\ell\). The classification of rational cyclic isogeny degrees excludes every such \(\ell>3\). If \(E\) has no three-isogeny and all its two-neighbors are nonsplit, each neighbor has exactly one rational two-kernel, namely the dual, and has the same odd torsion representations. Thus no other fully split curve occurs in the rational isogeny class. A general isogeny factors through multiplication by an integer followed by a cyclic isogeny, and a rational cyclic kernel admits its rational prime-degree filtration. [Mazur–Kenku degree classification, Theorem 5.1](https://wrap.warwick.ac.uk/id/eprint/176222/1/WRAP-Mazur%27s-isogeny-theorem-Michaud-Jacobs-2023.pdf#page=16)

The verifier regenerates all 1,483 admissible cases in the displayed box. For each extreme root it computes an integer floor square root proving nonsquareness. At a good prime at most 71 it counts the finite group and verifies that the Frobenius polynomial has nonsquare discriminant modulo three. This excludes a rational three-line. Independent polynomial controls in characteristic 1009 check that the odd-multiplicity factors of \(pq\) and \(q(q-p)\) have degrees \(4h\) and \(4h-4\) respectively for the 25 tested values of \(h\).

For \(h=3\), use \(s=T^2\). After scaling \(A,B,C\) by 419904, let \(P(s)\) be the resulting integral polynomial for the right-root test; the scale on the test is a fourth power. The receipt gives integral \(Z(s),R(s)\) with \(4P=Z^2+R\). For \(s\ge16384^2\) the coefficient signs after shifting \(s\) by \(16384^2\) certify \(Z>0,\ R<0,\ -R<2Z-1\). Thus \((Z-1)^2<4P<Z^2\). The exact finite enumeration through \(T=50000\) includes every smaller admissible positive \(T\); negative \(T\) gives the same curve.

```sh
node verify-split-isogeny-census.mjs
```

The W122 team supplied the resonant construction. W100 derived the isogeny-class argument and verified the finite controls, with independent review by the project team.
