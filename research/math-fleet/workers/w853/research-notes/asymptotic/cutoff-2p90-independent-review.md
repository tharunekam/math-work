# Independent review of the \(2^{90}\) permanent cutoff

I checked the revised displacement split against the centered Gaussian omitted-minor bound and the large-range estimate in the independently reviewed \(2^{160}\) manuscript. They give \(\log(\operatorname{per}A/\operatorname{per}D)\ge L/(256n^2)\) for all \(n\ge2^{90}\).

For \(L<30n^2\), the natural scaling moves by at most \(\sqrt{30}/65536\) in log scale. Thus \(\delta=\|UU_0^{-1}-I\|_{\rm op}<1/8000\). The Frobenius comparison using \(S=MS_0M+tU(A-D)U\) gives \(\|S-S_0\|_F<.001\), and the trace and overlap bounds of the preceding proof persist. Its signed Gaussian estimate at \(n\ge2^{90}\) gives \(K=1224\), including the factor two for the two-exchange triangle bound. The one-row band prefactor is \(2\cdot2.7^2\cdot134K<2.5\cdot10^6\). For \(\tau=\sqrt{L/n}\ge 2^{26}\), the derivative error relative to \(L/n^2\) is at most \(2.5\cdot10^6(1.01/2^{26}+10.4/2^{45})<0.037627<11/256\). This leaves the required \(1/256\) from the capacity gain \(3/64=12/256\). For \(L\ge30n^2\) the earlier natural permanent estimate suffices.

For \(\tau\le2^{26}\) let \(B=J-S=B_0+E\), and let \(\Pi\) project onto the negative eigenvalues of \(B\). Since \(B_{ii}=1/n\) and \(B_0\succeq0\) with \((B_0)_{ii}=1/n\),
\[
 (|B|)_{ii}=\tfrac1n+2(B_-)_{ii},\qquad
 (B_-)_{ii}=-\langle\Pi e_i,Be_i\rangle
 \le\|Ee_i\|_2+\sqrt{\|\Pi B_0\Pi\|_{\rm op}/n}
 \le\|Ee_i\|_2+\sqrt{\|E\|_{\rm op}/n}.
\]
The last step uses \(\Pi B\Pi\preceq0\). The differentiated scaling equations give \(\|(\log u)'\|_\infty\le495\tau/n\). Thus \(\|S'\|_{\rm op}\le(990+15)\tau/n<2^{10}\tau/n\). Its row Euclidean norms are at most \((2\cdot495\cdot2.7+2.7^2\sqrt2)\tau/n^{3/2}<2^{12}\tau/n^{3/2}\), using the bound \(2L\) on the raw squared row change. Integrating along the interpolation gives \(n\max_i(|B|)_{ii}\le1+64\sqrt\tau+8192\tau/\sqrt n<2^{20}\).

The one-minor bound follows from \((6\cdot2^{20}+2112)K<2^{33}\). Here \(S\beta\) can be bounded by \(\max\beta_i\), and \(S|y|\) by \(8\|y\|_1/n\). For the two-minor bound, the row overlap gives inverse norm at most 516.5 and the total numerator is bounded by \(516.5(32+8K2^{20})+4K2^{20}<2^{43}\). Both bounds are divided by \(n\).

The neighboring-column scale difference has prefactor \(2.7^3(1+4\tau)<2^{33}\), with denominator \(n^2\). The scaled-column 1-norm and maximum norm have the claimed upper bounds \(2^{35}/n\) and \(2^{32}/n^{3/2}\). The common-child formula for the single minor then gives \(2^{32}/n^{3/2}+2^{78}/n^2\). In the weighted minor difference, the terms \(2.7\cdot2^{66}/n^4\) and \(2.7^2\cdot2^{78}/n^4\) together fit within \(2^{82}/n^4\); the other term fits within \(2^{35}/n^{7/2}\). One lost endpoint has size at most \(2^{36}/n^3\). The resulting normalized primitive error is at most \(2^{35}/\sqrt n+(2^{82}+2^{36})/n<0.004883<1/64\) at and beyond \(2^{90}\).

This review covers the paper inequality for the stated range. Smaller orders remain outside this cutoff result.

Independent W853 cutoff review, 6 December 2026.
