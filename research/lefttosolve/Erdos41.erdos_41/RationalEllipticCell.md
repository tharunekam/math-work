# A rational polynomial certificate for every geometric cell

The fifteen-moment proof in *FiniteEllipticCubicPrice.md* can replace the integral and Riemann sum by a single polynomial inequality evaluated on the whole rational unit interval. This gives the same finite price \(1.55018655\). Only 63 signed-integer comparisons are required for the cell inequality, independently of the billions of offsets in the grid.

Let \(h=15\), \(A=2^{30}\), \(r=(A-1)/A\), and \(\alpha=r^2\). Define the degree-\(2h\) polynomial
\[
P(u)=\sum_{m=0}^h 4^{-m}\binom{2m}{m}u^m(1-u)^m=\sum_{i=0}^{2h}p_i u^i,
\qquad
F(t)=\sum_{i=0}^{2h}\frac{p_i}{2i+1}t^{2i+1}.
\]
Form
\[
R(u)=\sum_{i=0}^{2h}\frac{p_i(1+\alpha+\cdots+\alpha^{2i})}{2i+1}u^i.
\]
The geometric-factorization identity gives \(F(t)-F(\alpha t)=(1-\alpha)t R(t^2)\). The required inequality is
\[
1-(1-u+u^2)\alpha^2R(u)^2\ge0 \qquad(0\le u\le1).
\]
In particular, with \(K(t)=t/\sqrt{1-t^2+t^4}\), it implies
\[
(1-\alpha)K(t)\ge\alpha\,[F(t)-F(\alpha t)]\qquad(0\le t\le1).
\]
This implication also holds where \(R(t^2)\) is negative.

For the certificate, let \(H\) be the least positive common denominator of the coefficients of \(R\), write \(\alpha=c/b\) in lowest terms, and use the integer coefficient list of
\[
S(u)=b^2 H^2-c^2(1-u+u^2)(H R(u))^2=\sum_{i=0}^{62} S_i u^i.
\]
For \(0\le k\le62\), the verifier computes \(D_k=\sum_{i=0}^k S_i\binom{62-i}{k-i}\). All 63 integers are strictly positive. Their largest binary length is 7565. For any nonnegative \(X,Y\) with \(X+Y>0\),
\[
(X+Y)^{62} S\!\left(\frac X{X+Y}\right)=\sum_{k=0}^{62}D_k X^kY^{62-k}\ge0 .
\]
The endpoints \(u=0,1\) are included. This coefficient proof also applies over the reals.

The finite sum now telescopes. Taking \(t=\alpha^d\), \(0\le d\le M=30A\), gives
\[
\sum_{d=0}^M K(\alpha^d)\ge\frac{\alpha}{1-\alpha}
                 \big[F(1)-F(\alpha^{M+1})\big].
\]
Rational evaluation gives \(F(1)=2845510083786574281361952/2638988580586656847123575\). At \(0\le t\le1/2\), the triangle inequality gives \(F(t)\le t\sum_i |p_i|4^{-i}/(2i+1)<2t\). The latter sum is exactly
\[
\frac{213236556193189949189219643710359072326521980566083}
     {204181851695319744174452827797522890486488812748800}.
\]
Since \(\alpha^{M+1}\le2^{-60}\), the same rational scalar as the fifteen-moment proof follows. Applying the identical construction at \(A=2^{18},h=6\) gives 27 strictly positive coefficients and the independent six-moment \(31/20\) bound. For the intermediate \(A=2^{24},h=10\) there are 43 positive coefficients.

The worker source *verify_rational_elliptic_cell.mjs* reproduces the rational coefficients, all homogenization tests and the endpoint/tail rational tests. The earlier pinned scalar certifies the final price comparison. The additional symbolic bridge and the complete reduction to the signed finite-packing theorem have separate kernel status.
