# The balanced Mellin pressure below height four

For \(k\ge1024,\ |\sigma|\le.04\), the exact conditional factor is zero-free throughout
\[
 Y=\Re y\ge2,\qquad |\Im y|\le Y-1.5.
\]
The limiting holomorphic pressure and its derivative are the pressure branch of dense_right_tail_mellin_pressure.md. At \(Y\ge24\) in this wedge its scaled derivative satisfies
\[
 |e^y f'(y,\sigma)|\le1.04|y|+5.4.
\]

For \(2\le Y\le8\) the unmodified positive rooted-tree checker of dense_right_tail_mellin_bounded.md applies, with \(9/8\) replaced by slope 1 and initial half-height .5. It used the entire closed spectral disk in every closed height interval. The adjacent old certificate covers \(Y\ge8\), since \(Y-1.5\le2+9(Y-4)/8\) there. The local normal-family and coupling argument over the union uses its open region of overlap (already near \(Y=4\) around the real axis). At equality on the outer lines the tree slack gives an open neighborhood at every point. Reproduce the extra compact comparison with the earlier source and floating-point flags:
~~~sh
./dense_right_tail_mellin_bounded 512 1024 2 8 .5 .04 768 1
~~~
All 768 boxes passed. The maximum deletion activities were 0.189263322829 and 0.145796176969, both below 1/5; the minimum supersolution slack exceeded .00001999. The execution exited zero.

For the slope bound use the reflected coordinates and notation of dense_right_tail_mellin_large_height.md. Here \(c<\sqrt2,\ |\alpha|\le.52,\ |q|,|d|<.511\), since \(|q-.5|=|d-.5|=|\sigma|/(2|2+\sigma|)\). Thus the kernel factor \(|\alpha|c^3<1.48\), the ordinary mass is below 2, and the diagonal-to-bulk marginal comparison still holds. The original supersolution and contraction bounds remain valid: they only use \(|\alpha|c^3\le1.75,\ |q|<c,\ c<1.51\), the stated flat-mass bound (replace .51 by .511), and \(e^{-24}\). The improved field bounds are again \(1.82e^{r-Y}+11P_Ye^{-Y}\), \(|Z-1|\le35D^2e^{-Y}\) and \(|H(z)-\alpha e^{-(y-z)}|\le110D^2e^{-Y}\) with \(D=Y+1\). For the last bound the only additional flat polynomial error uses \(.52(1+cY+.511c^2Y^2/2)e^{-Y}<D^2e^{-Y}\).

In the marginal evaluation use \(|g_0|\le1.69,\ |g|\le2.56,\ |g_0-1|\le.88e^{-\Re z},\ |g-1|\le1.75e^{-\Re z}\). Substitution in the displayed marginal proof gives error \(|e^zp(z)-g(y-z)|\le2100D^2 e^{-Y}\): the bracket error is at most \(6.2[c(1.82Y+11P_Y)+.511(1.82+11P_Y)]e^{-Y}\), and the two endpoint multipliers and the normalization are handled as before with \(|1-de^{-(y-z)}|\le1.511\). The original crossing convolution error may be replaced by \(24000D^3e^{-Y}\). Indeed the main replacement costs at most \(2Y(5.12+2100D^2e^{-Y})(2100D^2e^{-Y})\), leaving over \(2400D^3e^{-Y}\) for the elementary convolution-product and terminal terms as bounded in the earlier proof. The \(J_0\) and \(J_1\) errors remain below \(2300D^3e^{-Y}\) and \(26000D^3e^{-Y}\), respectively, charging the indicated changes of \(g_0,g\) and \(E\) in their displayed integrals. The single term \(q e^{-H(y)}/Z\) again has error under \(1000D^2e^{-Y}\). The same addition therefore yields
\[
 e^y f'=By+C+\epsilon,\qquad
 B=d+\alpha,\quad C=2e^{-\alpha}-(1+B)+2B I_0,\quad
 |\epsilon|\le10^5D^3e^{-Y}<.060 .
\]
Finally \(|B|<1.031,\ |I_0|\le .52 e^{.52}<.876,\ |2e^{-\alpha}|\le2e^{-.48}\). These give \(|C|<5.1\), proving the advertised coarse bound.
