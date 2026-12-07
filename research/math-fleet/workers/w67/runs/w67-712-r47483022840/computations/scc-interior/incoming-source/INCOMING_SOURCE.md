# Source prices using the incoming mass

Consider a finite weighted bipartite tournament with nonnegative vertex weights. Let \(U_i\) be outgoing mass, \(r_i=(1-U_i)_+\), \(D=\sum p_ir_i^2\). Choose a family of directed two-edge paths whose vertex sets meet every alternating square in a face, and let \(M\) be the sum of the products of the three vertex weights of the selected faces. Normalize the threshold to one and first suppose both part masses are at least one.

For a selected source \(i\), let \(m_i=\sum_{i\to b\to v}p_b p_v\) over its selected paths, \(q_i=\min(1,\sum_{d\to i}p_d)\), and \(k_i=1-q_i/2\). Use \(0<a,b<6,\ P>\max(a,b)\) and \(H\) from VARIANCE_DUAL.md. In each term use \((\alpha,c)=(a,P-b)\) on A and \((b,P-a)\) on B. Then
\[
 3D+PM \ge H(a,b)-\sum_{\mathrm{sources}\ i}\ell_i,\qquad
 \ell_i=\alpha\min(q_i m_i,p_i q_i k_i)-c p_i m_i
       \le k_i p_i (\alpha q_i-cp_i)_+ .
\tag{1}
\]
For \(0\le q\le1\), the last term is at most \(k_i\alpha^2q_i^2/(4c)\). In particular a source with \(p_i\ge\alpha q_i/c\) costs at most zero. This strengthens the weight cutoff when the incoming mass is less than one.

## Both refinements hold for every retained subset

In the order-and-inversion proof of VARIANCE_DUAL.md, fix any subset of the A sources to delete. Keep the ABB faces of the induced graph. For each retained selected face \(i\to b\to v\) one may add \(b\to v\to d\) for every \(d\) with \(v\to d\to i\). Every selected AAB face of the retained graph then covers all its alternating squares by these new ABB faces. The replacing cost is at most \(p_bp_v\min(U_v,\sum_{d\to i}p_d)/\max(1,U_v)\le q_i p_b p_v\). Thus all faces with retained source i cost at most \(q_i m_i\), using their original marginal as an upper bound even if some sinks were also deleted.

For a deleted source i, the retained outgoing mass at an opposite vertex goes down by \(p_i\) precisely when that opposite vertex sends to i. In the first unit by the retained order, this accounts for a set of length at most \(q_i\). The integral of \(1-x\) on any such set in \([0,1]\) is at most \(\int_0^{q_i}(1-x)\,dx=q_i k_i\). This follows by moving its mass into the initial interval; the integrand on the interval is always at least the integrand to its right. The loss budgets add pointwise even when several sources are deleted and their incoming sets overlap. Both bounds hold for every choice of retained subset, regardless of its induced order. Choose independently the cheaper option per source.

Repeat with the two parts exchanged. With the same multipliers and original deficits as in VARIANCE_DUAL.md, the unused face charge on this side is \(c\sum p_i m_i\), proving the first inequality in (1). Put \(z=\min(m_i,k_i p_i)\). Then \(\ell_i=\alpha q_i z-c p_i m_i\le (\alpha q_i-cp_i)z\). Since \(0\le z\le k_i p_i\), (1) follows, including at zero incoming mass.

## Consequences at coefficient eight

Take \(a=b=40/37,P=8\). If each selected source satisfies \(p_i\ge(5/32)\min(t,\mathrm{incoming}_i)\), the coefficient-eight block inequality holds for arbitrary nonnegative weights and threshold \(t>0\). The same source-aware replacement applies to every count-based row of VARIANCE_DUAL.md: use the cutoff \((\alpha/c)\min(t,\mathrm{incoming}_i)\) in place of \((\alpha/c)t\), since \(2q_i^2-q_i^3\le1\). In particular a violating model must have at least nine sources below the former cutoff with \(\alpha/c=47/193\). At normalized part masses at least one this follows directly from the exact price \(H(47/30,47/30)-8(47/30)^2/(8(193/30))=2311601/2310210>1\).

For starting masses with one part below \(t\), the radial violating minimum of BLOCK_SPARSIFICATION.md has both parts above \(t\) and is obtained by increasing the scale. When weights are multiplied by \(\lambda\ge1\), \(p_i/\min(t,\mathrm{incoming}_i)\) cannot decrease wherever the denominator is positive. A zero incoming mass stays zero and cannot satisfy the strict small-source inequality. Therefore the new count-based conditions pass to the radial minimum. The elementary block inequality covers total mass at most \(t\).

## Additional stationary information

At a stationary minimum with \(P=8\), write \(I_i=\sum_{d\to i}p_dr_d\). Let \(\widehat m_i\) be the marginal over all selected faces containing i, irrespective of its role. The coordinate derivative is \(3r_i^2-6I_i+8\widehat m_i=0\), and \(m_i\le\widehat m_i\le3I_i/4\). The latter bound also holds at an interior minimum perturbed by a nonnegative linear price. From \(z\le m_i,\ z\le k_i p_i\) one gets
\[
 \ell_i\le \alpha q_i z-(c/k_i)z^2
 \le {k_i\alpha^2 q_i^2\over4c}
       -{c\over k_i}\left({k_i\alpha q_i\over2c}-{3 I_i\over4}\right)_+^2.
\]
This bound uses the true incident marginal and applies to both roles of the source-price inequality. It imposes no support-size or active-count restriction. The unrestricted coefficient-eight conclusion remains open.

Run node verify_incoming_source.mjs. Its proof-independent direct checks construct and validate covers, evaluate the first inequality of (1) at five price pairs, and check the unsigned local loss upper bound. The JSON gives the number of weighted comparisons, not a completeness claim about all weights.
