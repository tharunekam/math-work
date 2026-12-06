# Covered inputs from different independent copies

Let independently uniformly relabelled square-free cube graphs \(H_\ell\) contribute one column each to an arbitrary direction-specific Boolean readout. The graphs can differ, as can their densities. In a sequence with diffuse axis weights and \(\max_\ell v_\ell\to0\), vanishing full-square frequency implies output density at most \(1/2+o(1)\). If the output retains half the edges asymptotically, the output vacancy also vanishes. The number of columns may grow arbitrarily fast.

For column \(\ell\), write \(p_\ell,v_\ell,o_\ell\) for its edge density, vacancy and parallel-two square frequency. The signed incident-row Gram calculation gives
\[
 (2p_\ell-1)^2 \le n^{-1}+(1-1/n)(v_\ell-o_\ell).
\]
Consequently the marginal tends to \(1/2\) uniformly and \(o_\ell\le v_\ell+1/(n-1)\). The dihedrally symmetric physical square law \(P_\ell\) differs from a mixture \(Q_\ell\) of the uniform odd and the uniform adjacent-two laws by total variation
\[
 d_\ell=v_\ell+o_\ell+\tfrac12|f_{1,\ell}-f_{3,\ell}|
 \le 3v_\ell+2|p_\ell-1/2|+1/(n-1).
\]
Use the original total odd mass for the odd mixture weight and put the remainder on adjacent-two. The formula follows by counting individual pattern weights and using \(f_3-f_1=4p-2+2v\).

Write \(A,B\) for the two bits in one parallel pair and \(C,D\) for the other. Under either constituent of \(Q_\ell\), each of \(C,D\) is separately a fair bit independent of \((A,B)\). Their common fair law preserves this independence under mixing even though \(A,B\) may reveal the constituent. For \(P_\ell\),
\[
 \rho_\ell^2(C,(A,B))=\frac{\operatorname{Var}(\mathbb E[C\mid A,B])}{p_\ell(1-p_\ell)}
 \le \frac{3d_\ell}{p_\ell(1-p_\ell)}.
\]
Indeed the numerator is at most \(\mathbb E|\mathbb E[C\mid A,B]-p_\ell|\), equal to the distance from the product of its two marginals; the triangle inequality bounds that distance by \(3d_\ell\). Handle \(D\) and reverse the pairs in the same way. Singular values of tensor products multiply, so for the actual heterogeneous tuple the same bound on maximal correlation uses the largest column bound. Put \(t=\frac14\max_\ell\min(1,\sqrt{3d_\ell/[p_\ell(1-p_\ell)]})\). Then the covariance of any bounded \([0,1]\) function of one site word with any bounded function of the opposite two is at most \(t\) in absolute value. This estimate is uniform over all rules.

Let \(a,b\) be the means of the two chosen directional readouts and \(q_i,q_j\) their respective probabilities of retaining both parallel edges. If \(a,b>1/2\), the full probability is at least \((2b-1)q_i-2t\), by multiplying the pointwise two-event union bound by the first direction's double-occupancy indicator. Also \(q_i\ge2a-1\). For independent direction draws, counting diagonal draws separately at cost \(\alpha=\max_i\pi_i\), this proves
\[
 \left(\sum_i\pi_i(2\mu_i-1)_+\right)^2
     \le \rho_{\mathrm{full}}+\alpha+2t.
\]
Here \(\rho_{\mathrm{full}}\) may be computed by discarding repeated direction draws or conditioning on distinct draws.

The fourth-order term cancels in inclusion-exclusion for empty minus full. The four cross-pair moments are within \(t\) of \(ab\), and the four triple moments are within \(t\) of \(q_i b\) or \(q_j a\). For each distinct pair the resulting difference is
\[
 (1-2a)(1-2b)+q_i(1-2b)+q_j(1-2a)+O(8t),
\]
where the error has absolute value at most \(8t\). At output mean tending to one-half, the positive-part bound gives means tending to one-half in weighted \(L^1\). This proves both conclusions. These statements include inputs with vacancy identically zero and different column laws; they concern approximate full-square frequency and require no coupling between the source graphs themselves.


A direct finite covariance calculation improves the modulus. Put \(s=2C-1\) and sort by \(|(A,B)|\). Given that exactly one is present, the conditional mean is unchanged by exchanging \(A,B\). The three unnormalized first moments \(\mathbb E[s;\ |(A,B)|=u]\), for \(u=0,1,2\), are respectively
\[
 o/2-v,\qquad (f_3-f_1)/2=(2p-1)+v,\qquad -o/2.
\]
The singleton-pair state has probability at least \((1-v-o)/2\). In each other state the square of its unnormalized moment divided by its probability is at most that moment's absolute value. Therefore, omitting any state of zero probability, one can use
\[
 \rho_\ell^2\le
 \frac{v_\ell+o_\ell+2(2p_\ell-1+v_\ell)^2/(1-v_\ell-o_\ell)}
 {4p_\ell(1-p_\ell)} .
\]
In particular \(t=O(\sqrt{\max_\ell v_\ell+1/n})\) as \(\max_\ell v_\ell+1/n\to0\), by the signed Gram bound above. This computation avoids a square-root loss from the total-variation estimate.
