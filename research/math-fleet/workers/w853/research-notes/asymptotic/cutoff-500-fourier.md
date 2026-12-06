# The small and intermediate displacement ranges from order 500

For every \(500\le n\le549\), every path-band permutation with \(q=L/n^2\le.171\) satisfies \(\log(\mathrm{per}A/\mathrm{per}D)\ge q/256\). Here \(D_{ij}=|i-j|,\ A_{ij}=f(|i-j|)\), \(L=\sum_{d=1}^{n-1}(f(d)-d)^2\). The zero case is equality. The small-range replay covers nonidentity through .020, and the intermediate replay covers [.020,.171]. This proof uses the finite exact natural second/fourth moments over orders 500–699 in finite-schatten-medium.md (2481b857bc4ea51289254ab2cbced8adac3e8216). The intermediate checker independently reruns that finite moment certificate, yielding \(H_n=\mathrm{per}S_0/(n!/n^n)<1.194739570\) for these orders. The proofs for higher orders are in convex-cauchy-small.md (143e3fd697e7894a501053727399760a1d3f3819), finite-schatten-medium.md and reverse-holder-medium.md (e6dcef72e136565df501904abecba37f57fcf322).

## A row identity of the absolute Fourier multiplier

Use the same \(2n\)-circulant \(\mathcal E\) with first row \(0,\delta_1,\ldots,\delta_{n-1},0,\delta_{n-1},\ldots,\delta_1\). Its spectral absolute value \(\mathcal T\) is real symmetric and satisfies \(\mathcal T^2=\mathcal E^2\). Every row of \(\mathcal T\) therefore has squared Euclidean norm exactly \(2L\). Writing \(T\) for the first \(n\)-site restriction and \(U_{ii}=b_i/n,\ \overline{b^2}\le V_2,\ b_i\le M\), this gives
\[
 \|PUTUP\|_F^2\le\|UTU\|_F^2
 \le n^{-4}\sum_i b_i^2\,M^2\sum_{j=1}^{2n}\mathcal T_{ij}^2
 \le2 M^2 V_2 q/n .
\]
The identical bound holds for the signed restriction. The operator bound follows from Frobenius. This saves the mass in the omitted rows and the variation of the natural scales. It changes both the cross-Gram spectral envelope and Frobenius envelope in the previous medium comparison. Every other intermediate-displacement step, including the dual Schatten lower and conditional row moments, uses the existing signed-core and reverse-Hölder proofs. The uniform natural centered squared-row cap is again below .394 (actual checked upper .393652642). The odd witness uses numerator .00756 and denominator .01543, versus the computed .007575509 and .015406966. The grid at \((500,.171)\) supplies the raw common overlap \(\ge.305061364\).

## Group the natural covariance with the Fourier term on the Cauchy circle

Use \(Z=PUTUP\), \(B_0=J-S_0\succeq0\). Define \(z_i=B_0^{1/2}e_i\), and extend \(f_i=b_i z_i\) by zero to the second half of the \(2n\)-cycle. The Fourier argument of perturbed-fourier-chains.md (8e17948fd46464dbabdbaea96ec160a7f0e4bcac), now with no mixing by \(V\) in the natural covariance, yields
\[
 \mathrm{tr}(B_0 Z)\le q \sum_{s\ge1}
 \frac{4}{\pi(4s^2-1)}\sum_i\|f_{i+s}-f_i\|^2 .
\]
Here \(B_0=P B_0P\), so the outer projections may be removed inside the trace. The preceding Fourier result follows by the displacement prefix estimate on the circulant eigenvalue, followed by the cosine series for \(2|\sin(\theta/2)|\) and Parseval. For \(s\le N=500\), the increment sum is at most
\[
 \min\left(4V_2,\frac{s}{N}\,[2 M^2+M W+35 v_+^2]\right).
\]
Indeed each internal pair contributes \((b_i-b_{i+s})^2/n+2b_i b_{i+s}a_i a_{i+s}s/n^2\), by the exact natural Gram distances. Summing the first term uses the total variation bound \(W\) and the sup difference \(M\). The second uses \(b_i\le v_+a_i\) and the fourth scale moment 17.5. At most \(2s\) boundary crossings cost \(M^2/n\) apiece. The unconditional squared difference sum is at most \(4V_2\) for every shift. The replay sums the first 500 rational envelopes using \(1/\pi<8/25\), then uses the telescoping tail weight. Call the resulting upper bound on \(\mathrm{tr}(B_0 Z)\) \(J_*\).

For the circle radius \(R\), the complex covariance majorant of convex-cauchy-small.md is \(C_R=B_0+R Z+R C_{\mathrm{scale}}\). The earlier estimates give \(\|C_{\mathrm{scale}}\|_F\le(2t+t^2)\sqrt\sigma+\gamma\) and \(\|C_{\mathrm{scale}}\|_{\rm op}\le(2t+t^2)\lambda+\gamma\), with the notation of that note. Let \(z=M\sqrt{2 V_2 q/n}\). Bounding the first two summands together gives
\[
 \|B_0+RZ\|_F\le\sqrt{\sigma+(Rz)^2+2R J_*},\qquad
 \|B_0+RZ\|_{\rm op}\le
  [\lambda+Rz+\sqrt{(\lambda-Rz)^2+4R J_*}]/2 .
\]
The spectral inequality is the two-block Gram bound from signed-core-medium.md (fec1da113ef64ed21caec0a908153af1e400bf98). Add the scale bounds afterward. Both resulting bounds apply also to the complex symmetric cross kernel \(B(\zeta)=B_0+\zeta(B-B_0)\), \(|\zeta|=R\): positivity of the block covariance implies \(B(\zeta)=C_R^{1/2}KC_R^{1/2}\) for a contraction \(K\) on its support, whence the operator and Schatten-Frobenius inequalities. The checker takes their minimum with the earlier triangle estimates. All Cauchy remainder and reverse-order moment arguments retain their previous forms.

At \((500,0)\), the archived one-sided-band-ledger.js envelope (580bb4a4ee9519099a2b67465b4bf69b6ce51e85) computes \(K[1]=11.6229643,\ K[2]=31.0776888,\ h[2]=7.8468614,\ s=1.7238731\), rounded by the ledger; we use 11.624, 31.078, 7.848 and 1.724. At \((500,.020)\), interpolation-shape.js (bbb02690f90bf8887cd4a49eb8e3e2db0a79b6de) gives raw overlap .368762596. The derivative and scale-average proof of convex-cauchy-small.md applies with these inputs. The new Cauchy radius is rounded down from \(.40/\sqrt{q_+}\) and both finite polynomials are retained through degree 30. The independently verified natural lower exceeds 1.1844420, of which 1.18 is used.

Run node grouped-cauchy-500.js for the small range and node row-square-medium-500.js profile.json for the intermediate range. The combined receipt is their JSON output under the keys small and medium. Both programs use rational directed bounds; the finite scale proposals in the second are verified by exact integer residuals before use.
