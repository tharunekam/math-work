# A constructive moderate-density test for a positive derivative

Let \(\mu\) be a finite atomless measure and \(J\) an open interval. Write \(D(I)=\mu(I)/|I|\). Fix \(d>0\) and \(0<\eta<d/4\). Assume that \(J\) contains arbitrarily short closed intervals of density \(d\) in some compact subinterval of \(J\). Suppose
\[
 \lim_{r\downarrow0}
 \sup_{\substack{I\subset J,\ 0<|I|\le r\\|D(I)-d|\le 3\eta}}
 \frac{|\mu(I_{\rm left})-\mu(I_{\rm right})|}{|I|}=0,               \tag{1}
\]
where the two halves have equal length. Then there is an \(x\in J\) where the ordinary two-sided CDF derivative exists and belongs to \([d-\eta,d+\eta]\). The condition concerns one split per interval; no common centre or prior derivative assumption is required.

**Selecting a nested sequence.** Choose a sufficiently short starting interval \(I_0\) of density \(d\), with ample room in \(J\). If \(D(I_n)>d\), take the less dense half, and if \(D(I_n)<d\), take the more dense half. At equality take either. The step changes the density by precisely the half imbalance in (1). Choose the starting scale so that every step from the band has size at most \(\eta/2\). The chosen densities stay in \([d-\eta/2,d+\eta/2]\). If they cross \(d\) infinitely often, their overshoots vanish and every intervening monotone segment stays between successive overshoots. Otherwise the sequence is eventually monotone. Hence \(D(I_n)\to L\in[d-\eta/2,d+\eta/2]\). Write \(x\) for the intersection of the nested intervals.

**Controlling translates and dyadic boundaries.** Uniformly for short \(I\) with \(|D(I)-d|\le2\eta\), the mass of every subinterval \(B\subset I\) is
\[
     \mu(B)=|B|D(I)+o(|I|).
\]
Indeed subdivide to any fixed dyadic depth \(k\). All ancestor densities stay in the larger band for sufficiently short \(I\), and the final cell densities differ from \(D(I)\) by at most \(k\) times the supremum in (1). Approximate the two endpoints of \(B\) by that grid at cost \(O_d(2^{-k}|I|)\), then let \(k\) increase.

Any translate \(I'\) of \(I_n\) by at most \(|I_n|/2\) has density \(D(I_n)+o(1)\), uniformly. Otherwise by continuity of density under translation, at a first intermediate translate the density differs by a fixed sufficiently small amount while still inside \([d-2\eta,d+2\eta]\). The intersection with \(I_n\) has length at least \(|I_n|/2\). Applying the subinterval estimate to that common interval in both parent intervals gives a contradiction. Iterating a bounded number of times treats translates by up to \(3|I_n|\); all intervals remain inside \(J\) for large \(n\). The same reasoning applies even if \(x\) is an endpoint of infinitely many chosen intervals. It follows that the masses of all oriented intervals from \(x\) of lengths between \(|I_n|/2\) and \(|I_n|\), on either side, divided by their lengths converge uniformly to \(L\). These lengths cover all small radii, proving the assertion.

**Specialization to the ordinary Euler law.** Work in the log coordinate \(Y\), then use \(X=\exp(-Y)\) at interior points. In any given interior \(J\), arbitrarily short intervals of density \(d\) exist in a fixed compact subinterval. Choose a point of zero derivative (singularity) and an attained point (infinite one-sided density) in its interior. For every sufficiently small fixed interval length these supply densities on opposite sides of \(d\); translate continuously between them. Thus only (1) needs to be verified to produce a genuine positive derivative.

For any fixed finite collection of exponent bands \(0<a_i<b_i<1/2\), use the fixed thresholds from low-count-fourier-derivative-criterion.md. In the supremum take \(H=1/|I|\), and replace both half masses in its numerator by the corresponding masses restricted to low counts in every band. The difference in the normalized signed numerator is \(O(H^{-\epsilon})\), uniformly in the interval location; this follows from (1) of that note by taking half-length subwindows. Retain the full measure for the eligibility test \(D(I)\). Consequently uniform decay of this low-count imbalance on just one interval \(J\) and one positive density band disproves the universal nonexistence assertion. Conversely, if there is nowhere a finite positive derivative, every such \(J,d,\eta\) must admit \(\epsilon_{J,d,\eta}>0\) and arbitrarily short eligible intervals with normalized low-count half imbalance at least that constant.

The known infinite one-sided slopes at attained ratios alone do not establish the required balance or its failure on all moderate-density intervals. A heavy cusp belongs outside the eligibility band at its own centre. A fixed-scale transition from such a cusp to a moderate neighbour can violate balance, but the known opposite-side upper estimates do not imply a moderate neighbour within a fixed multiple of that scale. This criterion gives a construction if its arithmetic premise is verified. No verification of (1) for the actual Euler law on an entire interval is currently supplied.
