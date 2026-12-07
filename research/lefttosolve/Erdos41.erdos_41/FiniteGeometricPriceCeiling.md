# A universal finite upper bound for the geometric cubic-price grid

Every finite instance of `ParameterizedPairGrid.Data`, with arbitrary integral angular directions and arbitrary admissible shifts, has normalized price ratio at most \(16/9\). Consequently this entire finite certificate family cannot exclude price \(2\). This is a bound on the exact discrete method, independent of asymptotic pure-profile optimality.

Write \(r=B/A\), \(\alpha=r^2\), \(t_d=\alpha^d\). The case \(A=B\) has zero numerator; under the data hypotheses \(0<B\le A\). With \(A>B\), divide the actual diagonal sum by \(A^E\). Its \(d\)-term is
\[
 m_d(J-d-s_d)_+\,r^{6s_d}t_d(x_dt_d+y_d),\qquad m_0=1,\quad m_d=2\ (d>0).
\]
Here the angular coefficients satisfy \(x_d^2+y_d^2\le2D^2\); safety says \(r^{12s_d}(1+t_d^6)\le1\). By Cauchy–Schwarz,
\[
 r^{6s_d}t_d(x_dt_d+y_d)\le \sqrt2\,D{t_d\over\sqrt{1-t_d^2+t_d^4}}
                           \le \sqrt{\tfrac83}\,D\,t_d.
\]
For the final step use \(1-u+u^2\ge3/4\); equivalently \(4(1+t^6)-3(1+t^2)=(1+t^2)(1-2t^2)^2\). Thus the diagonal sum is at most \(\sqrt{8/3}\,DJ A^E(1+\alpha)/(1-\alpha)\). This uses \(\sum_{d\ge0}m_d\alpha^d=(1+\alpha)/(1-\alpha)\), without assuming the mesh is fine.

Remove the positive endpoint costs in the two denominator factors of the normalized price. The resulting upper bound is
\[
 {1\over3}\,{(1-r^4)^3\over1-r^{12}}\,
          { (1+\alpha)^2\over (1-\alpha)^2 }
 = { (1+\alpha)^4\over3(1+\alpha^2+\alpha^4)}
 \le {16\over9}.
\]
The final polynomial identity is
\[
 16(1+\alpha^2+\alpha^4)-3(1+\alpha)^4
  =(1-\alpha)^2(13+14\alpha+13\alpha^2).
\]
When \(D=0\), the disk condition makes the whole signal zero, so no positive price can be certified. At \(D>0\) the original costs are strictly positive and the stated ratio is defined. The rational bound applies to every actual finite choice of the horizon, cutoff, radius, and direction coefficients. The unconditional kernel theorem at price \(1.506577056202085\) and the coefficient-two repeated-pattern criterion therefore use different geometric information.
