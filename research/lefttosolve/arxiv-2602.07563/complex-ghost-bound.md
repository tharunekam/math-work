# Taking the finite ghost-rate limit for complex parameters

Let \(B\) be the sum of the \(mn\) ordinary exponential costs and let \(1\le k\le\min(m,n)\). For a fixed ordinary board with nonnegative entries, average the costs of all uniformly sampled size-\(k\) matchings. Each edge appears with probability \(k/(mn)\), giving \(C_{\rm ord}\le qB\), where \(q=k/(mn)\). Enabling any subset of nonnegative ghost costs yields an optimum in \([0,qB]\). The same board bound works for the smaller matching after one column is deleted, since \((k-1)/(m(n-1))\le q\) when \(n\ge k\) and \(n>1\). The size-zero matching has cost zero. The fixed-board estimate remains valid if one disables the distinguished ghost in the larger problem.

For \(\Re z<mn/k\), put \(t=q\max(\Re z,0)<1\) and \(D=\exp(tB)\). For each such optimizer cost \(P\),
\[
  |e^{zP}|=e^{(\Re z)P}\le D.
\]
Hence on a fixed ordinary board one may apply the finite-volume estimate in ghost-volume-bridge.md to the statistic divided by \(D\). Multiplication back by \(D\) bounds its error in absolute value by
\[
 hD B^{d+1}\left[n\binom nd+\binom n{d+1}\right].
\]
The board total is a sum of independent unit exponentials. For \(t<t'<1\), \(B^{d+1}e^{tB}\le K e^{t'B}\) for a finite constant \(K\), and \(\mathbb E[e^{t'B}]=(1-t')^{-mn}\). The error therefore tends to zero after integration over the ordinary board. The limiting stratum integrals themselves are absolutely integrable, with the analogous upper bound \(\binom nd B^dD\).

Tie handling can be made pointwise for this limit. Record zero when the relevant physical support is nonunique. On other boards use the unique qualifying support and the specified exponential weight. When the ordinary and ghost costs are nonnegative, any support with total cost at most \(B\) uses only ghost costs at most \(B\). Deleting the larger ghost costs therefore preserves the entire set of minimizers, including all ties. Away from the nonnegative orthant the ghost law has mass zero and the input statistic may be set to zero. For the mixed statistic, use the same convention separately for the two physical optimizers. On the original positive-rate product board it agrees almost surely with arbitrary tie-breaking because distinct physical sums agree only on null hyperplanes.

For fixed enabled costs at all columns except \(b\), write \(V\) for the larger optimum with the distinguished ghost disabled, and \(P\) for the smaller optimum avoiding \(b\). Integrating the distinguished coordinate uses the complex identity
\[
  \int_0^{V-P} z\exp(z(P+x))\,dx=e^{zV}-e^{zP}.
\]
These bounds justify the ordinary finite-volume derivation for every finite complex \(z\) in the registered open disk, and in fact throughout \(\Re z<mn/k\). They remove the need to extend a negative-real identity by analytic continuation. The sharp real-part bound concerns convergence and the recurrence. It gives no zero-free half-plane for balanced boards. The unrestricted zero-free disk and the complete formal assembly of the matching identities remain open.
