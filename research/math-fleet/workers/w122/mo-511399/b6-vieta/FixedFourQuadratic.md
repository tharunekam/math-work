# The B6 quadratic input and input 4 meet only at zero

The coefficient triple is \((8,b,c)\), with \(c=576b^3+432b^2+105b+8\). We prove that its two proposed inputs \(4\) and \(576b^2+240b+28\) cannot both work at any positive integer \(b\).

Put \(q=4b+1\). Factoring \(4c+1=(4b+1)(576b^2+288b+33)\) reduces the first input to \(12q^2-11z^2=1\). The square required for the quadratic input is
\[
 y^2=288q^2-96q+33=2(12q-2)^2+25.
\]
Since \(2\) is a nonsquare modulo five, \(5\mid y\) and \(5\mid12q-2\). Thus \(v=y/5>0,\ w=(12q-2)/5>0\) satisfy \(v^2-2w^2=1\). The positive norm-one elements are \(G=v+w\sqrt2=\beta^n,\ \beta=3+2\sqrt2,\ n\ge1\).

Let \(H=6q+z\sqrt{33}\) with \(z>0\). It has norm three. Put \(\alpha=23+4\sqrt{33}\). Multiplication by a suitable integer power of \(\alpha\) puts \(H\) in the interval \([\sqrt{3/\alpha},\sqrt{3\alpha}]\). Any element \(X+Z\sqrt{33}\) there has \(|Z|\le1\), since the end values give \(|Z|=1\). Its only possible values are \(6\pm\sqrt{33}\), which differ by a factor of \(\alpha\). Therefore \(H=H_0\alpha^j,\ H_0=6+\sqrt{33},\ j\ge0\). As \(12q=H+3/H=2+5(G-G^{-1})/(2\sqrt2)\), writing \(c_0=5/(2\sqrt2)\) gives
\[
 0 < H-c_0G=2-3/H-c_0/G < 2.
\]
Here \(H\ge H_0>11,\ G\ge\beta>5,\ c_0<2\). In particular \(0<H/(c_0G)-1<2\beta^{-n}\) and \(j<n\), since \(H_0>c_0+2,\ \alpha>\beta\).

Apply Matveev's explicit three-logarithm inequality to \(\alpha,\beta,\eta=H_0/c_0\), with exponents \(j,-n,1\) in \(\mathbb Q(\sqrt2,\sqrt{33})\) of degree four. For \(j=0\) the underlying first equation already gives \(b=0\); assume \(j\ge1\). Admissible values of the three height factors are \(8,4,32\). For the two units, \(4h(\alpha)=2\log\alpha\) and \(4h(\beta)=2\log\beta\). For \(\eta=(2\sqrt2)H_0/5\), the height triangle inequality gives \(h(\eta)\le \log(2\sqrt2)+\log12+\log5<6\). The factors also dominate the absolute logarithms and \(0.16\). The nonzero product form bounded above has
\[
 \log|H/(c_0G)-1|
 > -1.4\,30^6\,3^{4.5}\,4^2(1+\log4)\,8\cdot4\cdot32\,(1+\log n).
\]
The coefficient is less than \(10^{17}\). The upper bound then gives \(n<10^{18}(1+\log n)\), whence \(j<n<10^{22}\) by monotonicity of \(t/(1+\log t)\). [Matveev's inequality, Theorem 4 of Bravo and Luca](https://cs.uwaterloo.ca/journals/JIS/VOL17/Bravo/luca37.pdf#page=5)

Write \(\tau=\log\alpha/\log\beta,\ \mu=\log\eta/\log\beta,\ M=10^{22}\). The [directed-arithmetic verifier](h4-quadratic-verify.cjs) proves for
\[
  P=614574333572831957337654,\qquad Q=282991508303501562574931
\]
that \(\|Q\mu\|-M|Q\tau-P|>1/16\), where the double bars denote distance to the nearest integer. Therefore
\[
 1/(16Q)<|j\tau-n+\mu|<2\beta^{-n}.
\]
The lower inequality follows from \(Qn-jP\in\mathbb Z\), and the upper one from \(0<\log(1+x)<x\) for positive \(x\) and \(\log\beta>1\). Since \(5^{36}>32Q\) and \(\beta>5\), it suffices to check \(0\le j,n\le36\). The verifier runs both exact Pell recurrences on this range. The only common integral \(q\equiv1\bmod4\) is \(1\), at \(j=0,n=1\), yielding \(b=0\). Its directed logarithm enclosure uses binary range reduction at both 256 and 384 fractional bits, with 200 terms of the atanh series. The omitted positive tail for the logarithm is at most \(2(1/3)^{401}/(401(1-1/9))<2^{-384}\). [Exact certificate and recurrence result](h4-quadratic-result.json)

A positive rescaling retaining \(3,4,6\) has first coefficient \(A\mid\gcd(24,32,48)=8\). Thus its original parameter \(b=8k/A\) is integral, and the same exclusion applies.

~~~sh
node h4-quadratic-verify.cjs
~~~
