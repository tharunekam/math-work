# Explicit aspect-dependent correction to the logarithmic spectral mean

The exact finite determinant in the [logarithmic spectral law](logarithmic-spectral-law.md) also follows from the **earlier** [contiguous reduction, §1](CONTIGUOUS_NEWTON_REDUCTION.md) and its [Schur determinant factorization](SCHUR_GRAM_FRONTIER.md). In their notation
\[
 \det C=\prod_{r+s\le k-2}\frac{(mn/k)(k-r-s-1)}{(m-r)(n-s)}.
\]
Indeed cancellation of \(A_0=(m)_k(n)_kR^{-k}/k!\) against the positive pivots in the physical overlap derivation gives exactly this product, with \(R=mn/k\). The overlap argument independently derives that earlier invariant from the matching law. The finite-size expansion and logarithmic transportation bounds then use it.

For \(a=k/m,\ b=k/n,\ G=-3/2-L(a)-L(b)\), put \(I(a)=\int_0^1\log(1-at)\,dt\), where \(I(0)=0\), \(I(1)=-1\), and \(I(a)=-1-(1-a)\log(1-a)/a\) in the interior. Uniformly in both board dimensions, the signed determinant satisfies the stronger expansion
\[
 \frac1N\log\det C =
 G+\frac{\log k+G+\log(2\pi)+2I(a)+2I(b)}{k-1}
       +O\!\left(\frac{\log(2k)}{k^2}\right).
\]
The explicit aspect-dependent term varies continuously even when the smaller dimension equals \(k\).

For the proof reuse \(U_k,V_k\) from the preceding note. On \([0,1-1/k]\) the function \(g_a(t)=(1-t)\log(1-at)\) has \(0\le g_a''(t)\le2/(1-t)\). The trapezoid error on each cell of length \(1/k\) is bounded by \(k^{-2}\int_{\rm cell}|g_a''|/8\), by the integral remainder for linear interpolation. The sum through the penultimate cell is \(O(k^{-2}\log k)\). On the last cell, \(|g_a(t)|\le(1-t)|\log(1-t)|\) gives the same bound directly on its integral and trapezoid. The endpoints of \(g_a\) both vanish, so the trapezoid and the left sums on the full interval agree. Therefore \(V_k(a)=k^2 L(a)/2+O(\log(2k))\), with an absolute constant. The reflected function \(t\log t\) has the same estimate, with integral \(-1/4\).

Stirling's estimate with its \(O(1/r)\) remainder now gives
\[
 U_k=-\tfrac34k^2+\tfrac12k\log k+
       k\bigl(\tfrac12\log(2\pi)-1\bigr)+O(\log(2k)).
\]
Also \(\log[(m)_k/m^k]=\sum_{j=0}^{k-1}\log(1-aj/k)=kI(a)+O(\log(2k))\) uniformly. Indeed monotonicity bounds the error through the penultimate cell by \(|\log(1-a(1-1/k))|\le\log k\) in the unnormalized sum, and the final cell is controlled by the integral of \(-\log(1-t)\). The same bound holds for \(b\). Thus \(\log A_0=k[1+I(a)+I(b)]+O(\log(2k))\). Divide \(\log A_0+U_k-V_k(a)-V_k(b)\) by \(N=k(k-1)/2\) to obtain the displayed formula.
