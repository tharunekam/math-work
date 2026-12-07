# Rational integer charges for every geometric offset

The finite price calculation in *RationalEllipticCell.md* can use explicit rational formulas for every integer pair coefficient. The strongest grid gives an unconditional finite-price lower bound greater than 1.550186556306. The proof verifies 127 strictly positive coefficients once for the whole offset range.

Take \(A=D=2^{30}\), \(r=(A-1)/A\), \(\alpha=r^2\), \(h=15\), and let \(Q_L(w)=\sum_{j=0}^L 4^{-j}\binom{2j}{j}w^j\) for \(L=30\). For each offset \(d\), put \(t=r^{2d}\) and choose
\[
x_d=\lfloor D t Q_L((1-t^2)/2)\rfloor,\qquad
y_d=\lfloor D Q_L((1-t^2)/2)\rfloor .
\]
Each coefficient uses only rational arithmetic and an integer floor.

**Disk condition.** Let \(z=1-t^2\) and \(H_L(z)=8^LQ_L(z/2)\). The integer polynomial
\[
2\cdot 8^{2L}-(2-z)H_L(z)^2
\]
has nonnegative coefficients. The first \(L+1\) vanish. Since \(z\ge0\), \((1+t^2)Q_L((1-t^2)/2)^2\le2\), so \(x_d^2+y_d^2\le2D^2\).

**Signal condition.** Use the cell polynomial \(R_h\) from *RationalEllipticCell.md* and define
\[
C(t)=D(1+t^2)Q_L((1-t^2)/2)-(1+t).
\]
The floor inequality gives \(x_dt+y_d\ge C(t)\). Also \(C(t)>0\) because \(D\ge4\), \(Q_L\ge1\) and \(0\le t\le1\). Clear denominators from
\[
C(t)^2-2D^2\alpha^2(1+t^6)R_h(t^2)^2 .
\]
The resulting integer polynomial has degree 126. Substitution \(t=X/(X+Y)\) and multiplication by \((X+Y)^{126}\) give 127 strictly positive coefficients, each checked exactly. Their maximum binary length is 7870. Consequently
\[
\frac{x_dt+y_d}{\sqrt{1+t^6}} \ \ge\ \sqrt2 D\,\alpha R_h(t^2).
\]
The inequality follows even if the right-hand side is negative; in fact the homogeneous coefficients of \(R_h\) are positive. Let \(s_d\) be the minimal physical shift with \(r^{12s_d}(1+t^6)\le1\). By minimality, \(r^{6s_d}\sqrt{1+t^6}\ge r^6\). Multiplying gives
\[
r^{6s_d}(x_d t^2+y_dt)
 \ge \sqrt2 D r^6\, \alpha t R_h(t^2)
 = \frac{\sqrt2 D r^6\alpha}{1-\alpha}
   \big[F(t)-F(\alpha t)\big].
\]
This proves the signed lower signal with the full factor \(D\), preserving the integer floors on both coordinates. The bin at offset zero occurs once. Its normalized target \(\alpha R_h(1)\) is at most one by the previous degree-62 certificate, so using both orientations and subtracting one is valid. Summing the telescope gives the prior endpoint lower bound with \(D\) replacing \(D-1\). Accordingly multiply the previously certified normalized ratio by \(D^2/(D-1)^2\). The resulting rational lower bound exceeds 1.550186556306.

The checker also verifies the grids with \((A,h,L)=(2^{18},6,18),(2^{24},10,24),(2^{28},12,28)\). Their signal polynomials have degrees 76, 100 and 116. The \(2^{28}\) row provides rational coefficient choices for the \(2^{384018}\) absolute-rank obstruction. For the first two grids the normalized scalar lower bounds, before rank rounding, exceed 1.550081288074 and 1.550185085549.

Run `node verify_rational_elliptic_cell.mjs` to reproduce the disk and signal coefficient signs along with the endpoint and tail tests. The positivity and the underlying polynomial identities provide a finite rational path to the general rank-bin theorem. Full kernel verification of that path is tracked separately.
