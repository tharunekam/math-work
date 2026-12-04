# A complete Bernstein representation fails for the square pole profile

Let \(S(t)=\mathbb E\exp B_1(t)\) be the square limit in [the Poisson representation](SQUARE_SPACINGS_POISSON_PROFILE.md), with \(t=k^2(1-u)\), and let \(m_i=(-1)^i[t^{i+1}]\log S(t)\). The Taylor germ at zero is the analytic germ given by [the square limiting recurrence](SQUARE_LIMITING_ZERO.md), after reversing its sign convention; the two agree for small positive real \(t\) by uniqueness of the same finite-board limit.

If \(\log S\) were a complete Bernstein function, then \(\log S(t)/t\) would be Stieltjes. Its finite Taylor coefficients at zero would in particular make every matrix \((m_{i+j})_{0\le i,j<d}\) positive semidefinite. Indeed in the Stieltjes representation they are moments of the positive measure obtained by inversion of the integration variable, with a possible constant term as a point mass at zero.

There is an explicit integer witness in size seven. For \(a=(3,-229,2267,-7144,9165,-5077,1000)\),
\[
 \sum_{i,j=0}^6 a_i a_j m_{i+j}
 =-\frac{775593639862942946108339690128082771381319335627}
         {231692905339388430476300993219788800000000000000}<0.
\]
To reproduce the computation, set \(c_{s,0,r}=\mathbf 1_{r=0}\), \(c_{s,d,r}=0\) if \(d>r\), and otherwise
\[
  c_{s,d,r}=(c_{s+1,d,r-1}+c_{s,d-1,r-1}-c_{s,d,r-1})/(sd).
\]
For \(r\le13\) set \(f_r=\sum_{d=0}^r c_{1,d,r}\). Then \(l_0=0\), \(l_r=f_r-\sum_{j=1}^{r-1}j\,l_j f_{r-j}/r\) and \(m_i=(-1)^i l_{i+1}\). These use only finitely many rational operations. The first values of \(m_i\) are \(1,1/2,23/48,305/576,17893/29160\).

This obstruction applies specifically to the Stieltjes function \(\log S(t)/t\) and hence to the complete Bernstein proposal. It does not give a right-half-plane zero. For an ordinary Bernstein/Lévy representation the relevant moment sequence would instead have entries \((i+1)!\,m_i\), a different positivity question.
