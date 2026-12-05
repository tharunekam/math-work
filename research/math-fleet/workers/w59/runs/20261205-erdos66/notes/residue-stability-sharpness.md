# Sharp finite bounds for recovering residue weights from their sum distribution

The two powers of the modulus in the finite convolution step of the residue distribution argument are optimal. The same finite probability distribution attains both orders of error. The construction concerns arbitrary probability distributions on finite cyclic groups. Whether distributions arising from a single set of natural numbers can attain these orders is a separate question.

Let \(q\) be a prime congruent to \(3\bmod 4\), let \(L\ge q\), and put \(t=(qL)^{-1/4}/2\). On the additive group \(\mathbb F_q\), write \(U(x)=1/q\), \(D=\delta_0-U\), and let \(\chi\) be the quadratic character with \(\chi(0)=0\). Define
\[
 p=U+\frac t{\sqrt2}\left(D+\frac{\chi}{\sqrt q}\right).
\]
Half the nonzero elements are squares, so \(p\) has total mass one. For \(x\ne0\) its minimum is \(\bigl(1-t(1+\sqrt q)/\sqrt2\bigr)/q>0\), using \(t\le1/(2\sqrt q)\). Its value at zero exceeds \(1/q\).

For the unnormalized convolution \((f*g)(z)=\sum_x f(x)g(z-x)\), one has
\[
 D*D=D,\qquad D*\chi=\chi,\qquad \chi*\chi=-qD .
\]
The first two identities follow by averaging. To check the third at zero, use \(\chi(-1)=-1\) to obtain \(-(q-1)\). For \(z\ne0\), changing variables to \(y=2x/z-1\) gives
\[
 \sum_x\chi(x(z-x))=-\sum_y\chi(y^2-1)=1.
\]
Indeed the equation \(v^2=y^2-1\) has \(q-1\) solutions \((y,v)\) because \((y-v)(y+v)=1\). Counting instead by \(y\) gives \(q+\sum_y\chi(y^2-1)\).

Consequently \(p*p=U+t^2\chi/\sqrt q\), and
\[
 \|p*p-U\|_\infty=\frac1{4q\sqrt L},\qquad
 qp(0)-1=\frac{t(q-1)}{\sqrt2}.
\]
The negative deviations \(p(x)-1/q\) occur exactly at the \((q-1)/2\) quadratic nonresidues. Summing their magnitudes gives
\[
 \sup_{B\subseteq\mathbb F_q}\left|\sum_{x\in B}p(x)-\frac{|B|}{q}\right|
 =\frac{t(q-1)}{2\sqrt2}\left(\frac1q+\frac1{\sqrt q}\right).
\]
Thus the relative error at a single residue has order \(q^{3/4}L^{-1/4}\), and the subset discrepancy has order \(q^{1/4}L^{-1/4}\), with absolute comparison constants. In particular \(L=q^3\) leaves a relative error at zero tending to \(1/(2\sqrt2)\), and \(L=q\) leaves subset discrepancy tending to \(1/(4\sqrt2)\) as the primes grow. Improvements at those thresholds for sets of natural numbers would have to exploit additional features of their representation counts.
