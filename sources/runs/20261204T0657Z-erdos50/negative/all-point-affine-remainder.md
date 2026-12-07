# Totient-ratio approximants at every interior point

**Claim on paper.** For every nonattained \(x\in(0,1)\) and every \(\gamma<43/85\), there are infinitely many squarefree \(m\) with
\[
0<\varphi(m)/m-x\le m^{-\gamma}. \tag{1}
\]
As a consequence at no interior point \(x\) can the limiting totient-ratio distribution satisfy
\[
F(x+t)=F(x)+dt+O(|t|^s)\qquad(s>85/43)
\tag{2}
\]
for any finite \(d\). In particular it has no affine approximation with quadratic remainder at any interior point. This still permits the \(o(|t|)\) remainder in ordinary differentiability.

The inputs are the Guth–Maynard prime number theorem in intervals of length \(X^{17/30+\varepsilon}\) and Peck's bound, reproved by Maynard, \(\sum_{p_n\le X}(p_{n+1}-p_n)^2\ll_\varepsilon X^{5/4+\varepsilon}\). The numerical exponents below leave strict margins. [Guth and Maynard](https://annals.math.princeton.edu/2026/203-2/p06) · [Maynard, including attribution to Peck](https://arxiv.org/abs/1201.1787)

Let the current finite product be \(r=\varphi(m)/m>x\) and its effective target \(A=r/(r-x)\). Initialize \(A\) arbitrarily large with every prime factor of \(m\) smaller than or equal to \(A\): starting from 1, successively include primes above an arbitrarily large initial threshold until the next prime \(p\) would give a ratio at most \(x\). The crossing exists by divergence of the sum of reciprocals of primes. Just before it, \(A\ge p\). For nonattained \(x\) no intermediate ratio equals \(x\).

Starting with large \(A\), choose a candidate prime \(p\in[A+A^u,A+2A^u]\), where \(u=4/7>17/30\). There are \(\gg A^{4/7}/\log A\) such choices. After including \(p\), the effective target is
\[
S(p)=\frac{A(p-1)}{p-A}=A+\frac{A(A-1)}{p-A}.
\]
All \(S(p)\) are between fixed positive multiples of \(B=A^{10/7}\). Distinct candidate values are separated by \(\gg A^{6/7}\) from the derivative of this last expression and the spacing of integers.

Set \(v=11/25\). Call a prime gap meeting the range of the \(S(p)\) bad if its length exceeds \(B^v\). Bertrand's postulate suffices to put its lower prime at most \(C B\) for an absolute \(C\); the square-sum theorem applies to all these gaps. Their number is \(O_\varepsilon(B^{5/4-2v+\varepsilon})\), and their total length is \(O_\varepsilon(B^{5/4-v+\varepsilon})\). In a union of \(n\) intervals of total length \(\ell\), a set separated by \(D\) has at most \(n+\ell/D\) elements. Taking the gaps closed to avoid endpoint issues, the total number of bad candidates is
\[
O_\varepsilon\left(A^{37/70+(10/7)\varepsilon}
                 +A^{3/10+(10/7)\varepsilon}\right)
=o(A^{4/7}/\log A)
\]
when \(\varepsilon>0\) is sufficiently small. Consequently some candidate has a prime \(q>S(p)\) with \(q-S(p)\le B^v\). For a nonattained \(x\) the value \(S(p)\) cannot itself be prime because choosing it would hit \(x\) exactly. In any case, the bound by closed bad gaps would handle equality by looking in the next gap. Here \(q\asymp B\), and \(q>p\) for large \(A\).

After including both primes, \(r_{\rm new}>x\) and the new effective target is
\[
A_{\rm new}=\frac{S(p)(q-1)}{q-S(p)}\gg B^{2-v}=A^\kappa,\qquad
\kappa=78/35.
\]
The denominator grows by \(pq\ll A^\lambda\), \(\lambda=17/7\). Since \(\kappa>10/7\), the new target exceeds both primes just used, so repeating the block maintains squarefreeness. Choose any \(\kappa'<\kappa\) and \(\lambda'>\lambda\) sufficiently close to these exponents. For all large blocks \(A_{j+1}\ge A_j^{\kappa'}\) and \(m_{j+1}\le m_j A_j^{\lambda'}\). Summing the geometric upper estimates for the previous \(\log A_i\) yields
\[
\log m_j\le O(1)+\lambda'\sum_{i<j}\log A_i
 \le O(1)+\frac{\lambda'}{\kappa'-1}\log A_j .
\]
Since \(r_j-x=r_j/A_j\le1/A_j\), this proves (1) for any \(\gamma<(\kappa-1)/\lambda=43/85\), by leaving strict slack in \(\kappa',\lambda'\).

**Consequence for \(F\).** At an approximant \(r=\varphi(m)/m\), the cylinder selecting precisely the prime divisors of \(m\) through \(m^2\) puts mass \(\gg1/(m\log m)\) into \([r-3/m^2,r+1/m^2)\). This follows by CRT and the tail mean as in [the direct density proof](moving-cylinder-obstruction.md). If (2) held, the difference between the values of \(F\) at its endpoints would instead be
\[
O(m^{-2})+O((m^{-\gamma}+3m^{-2})^s)=o(1/(m\log m))
\]
on choosing \(1/s<\gamma<43/85\). This contradiction proves the assertion at nonattained \(x\); the known infinite left derivative excludes finite affine approximations at attained \(x\).

**Scope of the literature check.** Vincent Toulmonde's 2006 paper already studies lower bounds for increments by powers of the interval width, including the relevance of prime gaps. Its publisher's abstract does not supply the precise exponent or discuss this two-prime selection. No priority claim for (1), (2), or their method follows from this check. [Toulmonde, *Journal of Number Theory* 120 (2006), 1–12](https://doi.org/10.1016/j.jnt.2005.10.015)
