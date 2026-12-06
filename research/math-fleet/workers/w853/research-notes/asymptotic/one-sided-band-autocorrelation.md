# A one-sided autocorrelation estimate for the small-displacement permanent

For every \(n\ge700\) and \(q=L/n^2\le .020\), the scaled log permanent gap of the distance-band permutation is at least \(q/256\). Orders above 1000 already have the unrestricted comparison. Work on \(700\le n\le1500\) and retain the order-dependent parent-minor ledger. The exact finite scales and their comparison to the 4096-point profile in natural-profile/natural-finite-scales.md justify the same scale, moment, adjacent-difference, entry and overlap bounds for the newly included orders. The order-at-least-700 capacity result on \(q\ge.171\) is in capacity-displacement-0171.js. This note treats the low end independently.

In the recovered \(S_{ij}\) term, put \(W_d=\sum_i u_i^2u_{i+d}^2\) over the valid indices. Its signed band sum contains \(dW_d\) and a nonnegative perturbative correction. Because the primitive weights \(P_d\ge0\), only the positive part of
\[
  (d+1)W_{d+1}-dW_d \ \le\ W_{d+1}+d(W_{d+1}-W_d)_+
\]
needs an upper bound. The first term is at most \(m^2 V/n^3\), by the inequality between an autocorrelation and its value at zero and the bounded mean squared scale.

Write \(a_i=nu_i(t)\). By reflection, the natural-distance part of the adjacent reciprocal-scale difference has its sign pointing toward an increase of \(a_i\) on the left half and a decrease on the right half. This follows by cancelling the reflected summands in the two half-line sums, exactly as in cutoff-3000.md, and holds at every interpolation parameter for every positive reflection-symmetric vector \(u\). Thus every adjacent difference of \(a_i\) with the opposite sign is bounded by the absolute perturbed part alone. The summed shift bound in cutoff-28000000.md and cutoff-10000.md gives a bound \(2m^2 t\rho(D_1+e)\) for their total wrong-sign variation: the two endpoint contributions cost \(2m^2t\rho e\) and the interior costs \(2m^2t\rho D_1\). In this notation \(D_1\) bounds the ordinary total variation of \(a_i\) and \(e\) bounds its endpoint.

For \(b_i=a_i^2\), the wrong-sign variation is therefore at most \(K=4m^3t\rho(D_1+e)\). On the left half replace each \(b_i\) by its running maximum; reflect to obtain a nonnegative symmetric unimodal sequence \(c\). The excess \(e_i'=c_i-b_i\) has supremum at most \(K/2\): a deficit from any earlier maximum needs that much downward variation on the half interval. Its total variation, extending by zero, is at most \(2K\), since each increase of the excess requires a downward step of \(b\), the initial excess is zero, and the path is reflected. The zero extension of \(c\) has total variation at most \(2m^2\).

The autocorrelation of \(c\) is nonincreasing with the nonnegative lag. Indeed express \(c\) by its superlevel sets; all are centered intervals with the same reflection center, and their overlap decreases with increasing lag. Expand the autocorrelation of \(b=c-e'\). An increment of each cross correlation has absolute value bounded by \(\|e'\|_\infty\operatorname{TV}(c)\); for the autocorrelation of the excess use \(\|e'\|_\infty\operatorname{TV}(e')\). This proves
\[
 n^4(W_{d+1}-W_d)_+\le 2m^2K+K^2 .
\]
Thus one may use \(\min(2m^4+2m^3D_1,\ m^2V+2m^2K+K^2)\) for the recovered normalized band charge in every parameter interval. All other estimates are exactly the parent-midpoint computation of cutoff-1000.md. Integrating the eight intervals now gives adverse error at most 1.1071559 and endpoint capacity factor at least 1.1388772. Their difference exceeds \(1/256\). Replay with `node one-sided-band-ledger.js natural-profile/profile.json`.
