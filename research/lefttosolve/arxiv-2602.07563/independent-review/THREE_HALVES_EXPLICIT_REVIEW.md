# An explicit constant in the three-halves bound

This is a separate ordinary mathematical review of [the dimension theorem](../uniform-three-halves-rectangle.md). It does not assert a Lean check or settle the remaining rectangles. The proof works with the concrete sufficient condition

\[
                \max(m,n)\ge 400000\,k^{3/2},\qquad k\ge2 .
\]

Here is a reproducible estimate for the only unspecified constant needed at the last step. Use the notation and normalization of the theorem. In the range \(\beta\le1/2\), the preceding [increment calculation](../uniform-log-rectangle.md) gives \(\Re H_j>0.48\), \(0<\Delta h_j\le2/k\) increasing, and \(H_j=1+\Delta U_j-u\Delta V_j\). Both sequences of differences on the right increase. Their total variations sum to less than 3.3: on the row interval the derivatives satisfy \(0\le U'\le(30/29)^2\) and \(0\le V'\le2[(30/29)+(1/30)(30/29)^2]\). For the latter differentiate \((n/k)[j(j-1)/(j+n-k)]/(1-j/m)\), using that the derivative of the bracket belongs to \([0,1]\) and the bracket is at most \(j\). Hence \(p_j=\Delta h_j/H_j\) satisfies

\[
 \max|p_j|+\mathrm{TV}(p)\le
 [4/0.48+2(3.3)/0.48^2]/k <38/k .
\]

The contraction for \(s_j=r_j-r_{j-1}\) gives this last bound for \(|s_j|\), including \(s_1\), and therefore also for \(|r_j|/j\).

If \(\beta\ge1/2\) and \(j\le k/2\), the forcing in the increment recurrence is at most \(8/(kj)\), because \(\Re G_j\ge(j-1)/4\). Its homogeneous coefficient has modulus at most \(1-1/(3j)\). Thus \(|s_j|\le24/k\) by induction. For the later rows \(j\ge2\), use \(j-1\ge k/4\) and \(\Re G_j\ge(j-1)(1-j/k)/2\): the forcing is at most \(16/[k(1+k-j)]\). Harmonic summation bounds \(|s_j|\) by \([40+16\log(k/(1+k-j))]/k\). The other term \(|r_j|/j\) is at most \(24/k\) in the first half and \(14/k\) in the second by \(|r_j|\le7\). In both ranges of \(\beta\) we have

\[
 \sum_{j=1}^k \max(|s_j|,|r_j|/j)^2
 \le {1600\over k}\int_0^1(1+\log(1/x))^2\,dx
 ={8000\over k} < {10000\over k}.
\]

For the centered induction I verified the same-row sign using the identity at degree one. Translating from the old row with displacement \(\delta\), the translation remainder at order \(h\ge2\) has coefficient \((1-h)/h!\) after factorial normalization. The linear contributions combine to \(-d T_d(d-1)\delta S_{d-1}/j\); omitting this cancellation would lose the improved exponent. The estimate at the upper index is valid because the old out-of-range term has multiplier \(1-d/j=0\). Writing \(g=1-|A_d|\), the mixed coefficient is bounded by \(12\sqrt2\,\eta\sqrt g+72\eta^2\). The previous radius supplies exactly \(M\eta^2\) at degree two and at least as much at higher degrees. The two cases of inequality (5) are then strict with the stated \(M=10^6\).

In particular \(b_k\le100000/\sqrt k\). The terminal mean factor is nonzero; the absolute sum after its constant and zero linear terms is at most \(\sum_{d\ge2}(2k^2 b_k/m)^d\le1/2\) under the displayed sufficient condition. All inequalities are uniform over the open spectral disk and include the saturated shorter dimension.
