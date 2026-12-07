# Seven selected-face sources suffice at coefficient eight

Consider a finite bipartite tournament with nonnegative vertex masses. Write \(U_v\) for its outgoing mass, \(D_t=\sum_v p_v(t-U_v)_+^2\), and \(L=\sum_vp_v\). Fix a family of directed two-edge paths hitting every alternating directed square in a three-vertex face. Let \(M\) be the sum of the products of the three vertex masses over the selected faces. Count the distinct sources of selected AAB paths on side A and the distinct sources of selected ABB paths on side B. If their total is at most seven, then for all \(t\ge0\),
\[
 t^3-(t-L)_+^3\le 3D_t+8M .
\]
There is no cardinality bound on the vertices which are not sources. The proof uses the clipped-prefix row inequality of ATOM_FLOOR.md and the selected-face conversion of SOURCE_PRICE.md.

## A mass bound for a counterexample with finitely many sources

Scale \(t>0\) to one. For \(L\le1\), \(3D_1\ge 3L-6AB\), where \(A,B\) are the two part masses, because \(\sum p_vU_v=AB\). This exceeds or equals \(3L-3L^2+L^3\) by \(AB\le L^2/4\) and \(L\le1\). At \(L=1\) it is at least \(3/2\).

If this fixed orientation and cover violate the claim anywhere, minimize \(S=3D_1+8M\) on \(L\ge1\) and secondarily minimize \(L\) among its minimizers. Clipping a weight greater than one to one leaves the incoming neighbours' deficits zero, decreases or preserves its own term and all selected-face masses, and leaves \(L\ge1\). Compactness gives the two minima, with every weight at most one, and the first is global even without upper bounds on the coordinates. It has \(L>1\) and \(S<1\). Remove zero-weight vertices and restrict the cover. This cannot increase either source count; the two minimalities still hold under variation of the remaining coordinates.

Write \(r_v=(1-U_v)_+\), \(Z=\sum p_v r_v\). The marginal \(m_v^\circ\) is the sum of the products of the other two masses over all selected faces incident to \(v\). Differentiation at positive coordinates gives
\[
 3r_v^2+8m_v^\circ=6\sum_{b\to v}p_b r_b .
\]
Differentiation under common scaling gives \(S=2Z\). Thus \(Z<1/2\), while \(Z\ge A+B-AB=1-(A-1)(B-1)\). If \(A,B\le1\) and \(L\ge1\), then \(A+B-AB\ge L-L^2/4\ge3/4\); if \(A,B\) lie on opposite sides of one, the lower bound is at least one. In particular \(A,B>1\).

Every vertex receives an arc from a vertex of outgoing mass at most one. Indeed the marginal equation proves this when \(r_v>0\) or \(m_v^\circ>0\). Otherwise if all its incoming neighbours have \(U_b>1\), decreasing \(p_v\) slightly preserves their zero residuals, preserves the zero own term, and preserves the face term by \(m_v^\circ=0\). The total mass would decrease at the same minimizing score.

Remove all selected-face sources. Any square in the remaining orientation would be uncovered, so the core has no directed square. It is acyclic: in a shortest directed cycle of length at least six, the chord from its first to fourth vertex either closes a square or shortcuts two vertices. Fix a topological order of this core. Every core B vertex receiving from a core A vertex with outgoing mass at most one belongs to the outgoing neighbourhood of the *earliest* such core A vertex. All these B vertices together weigh at most one. Every remaining core B vertex receives from one of at most \(n_A\) A sources having outgoing mass at most one, so those vertices weigh at most \(n_A\). B-source masses sum to at most \(n_B\) by clipping. This proves \(B\le1+n_A+n_B\); the same bound holds for A. It applies at a least-mass violating minimizer for any finite source count.

## Tilted bilateral prefix bound

Let \(0<K<6,\ \delta\ge0,\ \gamma=K/2-K^2/12>0\), and \(H_0=K/2-K^2/36\). Define
\[
 H_\delta(K,T)=H_0+\delta(1-K/12)-\delta^2(1/12+T/(4\gamma)),\qquad
 C=K(K/2+\delta).
\]
Retain any subset of A sources together with all nonsources. On the first unit of B in the sorted prefix, for each retained A row put \(s_a=\int{\bf1}_{b\to a}\) and \(I_a=\int(1-u){\bf1}_{b\to a}\,du\). The clipped row inequality gives \(3r_a^2+c_a J_a\ge K I_a+\gamma s_a^2\), where \(c_a=K\min(1,1/U_a)\) and \(J_a\) is its inversion area. Apply \(\gamma s_a^2\ge\delta s_a-\delta^2/(4\gamma)\). The total error is at most \(A\delta^2/(4\gamma)\). Put \(q(u)=K(1-u)+\delta\). The scalar bound \(3(1-V)_+^2+qV\ge q-q^2/12\) holds for \(q\ge0,V\ge0\), including \(q>6\). Integrating gives \(H_0+\delta(1-K/12)-\delta^2/12\).

For a selected AAB source \(u\), write \(m_u=\sum_{u\to b\to v}p_b p_v\) over its selected paths only. Using original B deficits and replacing retained by original B outgoing mass in the dual integral costs at most \(p_u\int q=(K/2+\delta)p_u\) per deleted source. Retaining the source costs at most \(K m_u\) by clipped conversion. Required ABB faces cost at most \(K M_B\) where \(M_B\) denotes all selected ABB mass. These are valid for each subset and its own sorted order. Consequently
\[
 3D_1+K M_B+\sum_{u\in\mathcal S_A}\min(K m_u,(K/2+\delta)p_u)\ge H_\delta(K,A).
\]
The sum is at most \(\sqrt{n_A C M_A}\) by the product bound on a minimum and Cauchy, where \(M_A=\sum p_um_u\). Apply the symmetric inequality on side B. Combine with weights \(\theta\) and \(1-\theta\) and complete a square separately on the masses \(M_A,M_B\). For \(P>K,\ 0\le\theta\le1\) this yields
\[
 3D_1+P M\ \ge\ \theta H_\delta(K,A)+(1-\theta)H_\delta(K,B)
 -{\theta^2 n_A C\over4(P-(1-\theta)K)}
 -{(1-\theta)^2n_B C\over4(P-\theta K)} .
\]

If one side uses at most two sources, SOURCE_PRICE.md already gives the result. At most six sources in total are covered by BILATERAL_SOURCE.md. Up to swapping parts, the remaining seven-source pattern is \(n_A=3,n_B=4\). Its least-mass violating minimizer would have \(A,B\le8\). With \(K=15/4,\ \delta=1/20,\ \theta=5/8,\ P=8\), the last display gives
\[
 S\ge {11122423147\over10999008000}=1+{123415147\over10999008000}>1.
\]
The contradiction proves the claim. The mass bound uses the *total* count of selected-face sources, including heavy ones. This proof leaves unrestricted source counts open. The standalone rational replay is node verify_seven_source.mjs. SevenSourceMass.lean contains scalar helper declarations for the bound.
