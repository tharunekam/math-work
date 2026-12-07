# Integral inputs for the two marked auxiliary elliptic curves

Let \(K=\mathbf Q(\eta)\), \(\eta^3=R=16889935468\), and \(h=m/6\). For \(m=342,5208\), take \(h=57,868\) respectively. On the class of the known positive-\(V\) point, the auxiliary curve and its marked point are
\[
 A_h:\quad y^2=x^3+b_h,\qquad b_h=-h\eta^2(\eta-h)^3,\qquad
 Q_h=(\eta(\eta-h),\,\eta(\eta-h)^2).
\]
The rational-image function is \(v=x/[\eta(\eta-h)]\). In particular \(v(Q_h)=1\). The file models.sage constructs A342, Q342, A5208 and Q5208 directly and checks the coordinate change. It does not start a rank computation. The separate check.cjs verifies the same identities by integer polynomial arithmetic modulo \(\eta^3-R\); receipt.json gives the expanded coefficients of the curve and point in the basis \(1,\eta,\eta^2\).

For verification, write \(\beta=108\eta^2\), \(k=12N/m\), \(N=912056515272\), \(\delta=k-\beta\), and \(u=\beta/h\). Then \(k=u\eta\) and \(\delta=u(\eta-h)\). The original model had coefficient \(-\beta k^2\delta^3\), marked point \((k\delta,k\delta^2)\), and coordinates \((X,Y)=(u^2x,u^3y)\). This gives the displayed model without a search for an isomorphism.

No positive rational integer \(d>1\) may be scaled out as \(b_h/d^6\) while retaining an integral coefficient. Indeed
\[
 |\mathrm N_{K/\mathbf Q}(b_h)|=h^3R^2(R-h^3)^3
\]
has maximum rational prime exponent 8 at \(h=57\), and 16 at \(h=868\). An integral \(b_h/d^6\) would require \(d^{18}\) to divide this norm. This is a rational-scaling simplification. A minimal model under all \(K\)-scalings has not been established.

## Rank inputs and limitations

Both curves have \(j=0\), and their marked points have infinite order by the independent good-reduction certificates in the [cubic-field descent packet](../elliptic-six-descent/README.md). The CM automorphisms involving a primitive cube root of unity are not defined over this real cubic field.

The prime 103 divides \(R\) exactly once and divides neither \(h\). The defining cubic is Eisenstein there. At the unique prime \(\mathfrak p\) over 103 one has \(v_{\mathfrak p}(\eta)=1\), \(v_{\mathfrak p}(\eta-h)=0\), and \(v_{\mathfrak p}(b_h)=2\). For every \(q\in\mathbf Q^\times\), \(v_{\mathfrak p}(q)\) is a multiple of three. Hence \(b_h\) is never \(q\) times a cube in \(K\). In particular these are not \(K\)-isomorphic even to quadratic twists of rational \(j=0\) short models, whose short coefficients have form \(q d^3\) modulo sixth powers. The LMFDB elliptic-curve table lists only the field of discriminant \(-23\) in cubic signature \((1,1)\); the ramification at 103 distinguishes the present field. Consequently that table supplies neither auxiliary rank. [LMFDB cubic-field coverage](https://www.lmfdb.org/EllipticCurve/browse/3/)

The standard 3-isogenous curve has short coefficient \(-27b_h\). The kernel-point quadratic classes for the forward and dual isogenies are respectively \(-h(\eta-h)\) and \(3h(\eta-h)\). The first is negative in the real embedding. The second reduces to the nonsquare 24 at \((p,\eta\bmod p)=(37,13)\) for \(h=57\), and the nonsquare 17 at \((23,2)\) for \(h=868\). Any nonzero-\(x\) point of order three would require \(x^3=-4b\) by duplication, impossible since \(v_{\mathfrak p}(b)=2\) on both short models. Thus neither curve of either isogeny pair has \(K\)-rational three-torsion. Actual forward and dual 3-isogeny Selmer dimensions with sum at most two would certify the desired rank upper bound. Such dimensions have not been computed here.

For a two-descent the cubic algebra of nonzero \(x\)-coordinates of two-torsion is a field. Take \(\gamma^3=h\eta^2\); then a root of \(x^3+b_h\) is \((\eta-h)\gamma\), and \(\eta=\gamma^6/(h^2R)\). This is the pure ninth-degree field \(\mathbf Q(\gamma)\) with \(\gamma^9=h^3R^2\): the valuation of its rational radicand at 103 is 2, forcing ramification index divisible by 9 in any field containing the root. A rigorous rank upper bound below three remains the missing arithmetic input.
