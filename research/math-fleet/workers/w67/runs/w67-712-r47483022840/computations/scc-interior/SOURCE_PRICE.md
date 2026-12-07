# Linear prefix deletion and a universal correction depending only on source weights

Let a selected family of directed-path faces in a finite weighted bipartite tournament hit all alternating directed squares. Discard selected paths that cannot complete a square if desired. Write \(D_t=\sum p_v(t-U_v)_+^2\) and let \(M\) be selected mass. Let \(\mathcal S_A\) consist of A vertices that are sources of selected AAB paths. For \(B\ge t>0,\ 0\le K\le\min(P,6)\),
\[
 3D_t+PM\ \ge\ (K/2-K^2/36)t^3
 -\frac t2\sum_{u\in\mathcal S_A}p_u(Kt-Pp_u)_+ .
\tag{1}
\]
There is no condition on the number, weights, or orientations of opposite-side sources. Exchange parts for the corresponding other-side inequality.

Normalize \(t=1\). For each source write \(p=p_u\) and \(m_u=\sum_{u\to b\to v}p_b p_v\). Begin by retaining all vertices except any chosen set \(S\) of *deficient* AAB sources \(p_u<K/P\), and let \(x=\sum_{u\in S}p_u\). Both \(D_t\) and \(M\) in (1) always refer to the original graph. On the retained A rows take clipped ABB prices \(K\min(1,1/U_a)\), with price \(K\) if \(U_a=0\). Ordinary outgoing mass of a retained A vertex does not change. The retained graph has complete coverage on its induced squares. As in LOCAL_CLIPPED_COVER.md, converting an AAB path \(u\to b\to v\) through its sink \(v\) has clipped cost at most \(K p_b p_v\). Clipped cost for any ABB face is at most \(P\) times its weight. Thus the minimum priced ABB cost \(C\) on the retained graph obeys
\[
 C\le PM-P\sum_{u\in S}p_um_u+
      \sum_{u\notin S}(K-Pp_u)_+ m_u.
\tag{2}
\]
Every AAB face with its source in \(S\) has been deleted and these source-indexed faces are disjoint. An undeleted source may have lost some sinks, so bounding by its original \(m_u\) is valid.

Sort B by its clipped outgoing mass to the retained A vertices and take the first unit of original B mass. The row-prefix inequality implies that \(3D_A^{\rm retained}+C\) bounds below the integral of \(K(1-s)V_{\rm retained}(s)\). Use the original B deficit \(3(1-V_{\rm original})_+^2\). Since \(0\le V_{\rm original}-V_{\rm retained}\le x\), the reduction in dual charge relative to using the original \(V\) is at most \(Kx\int_0^1(1-s)\,ds=Kx/2\). The scalar square completion on \(V_{\rm original}\) gives the usual lower bound \(K/2-K^2/36\). The original A deficits include all retained A deficits. Combining this with (2), the loss attributed to \(u\) is at most
\[
 \begin{cases}
 (K-Pp)m_u, &\text{retain a deficient source},\\
 p(K/2-Pm_u),&\text{delete it}.
 \end{cases}
\]
Choose each option independently. If \(m_u\le p/2\), retaining costs at most \(p(K-Pp)/2\). If \(m_u\ge p/2\), deleting has the same upper bound. The resulting order may depend on the choice, but the bound \(Kx/2\) held for every order. Nondeficient sources give no loss. This proves (1) after rescaling the weights by \(t\). It also yields the stronger version in which the actual minimum of the two displayed costs is used for each deficient source.

By completing the square, \(p(K-Pp)/2\le K^2/(8P)\) on the deficient interval. Hence if there are at most \(n\) sources with \(p_u<Kt/P\), the normalized lower bound is
\[
 K/2-K^2/36-nK^2/(8P).
\tag{3}
\]
The following implications hold at *every* positive threshold, even without the initial assumption \(B\ge t\). If a strict counterexample has \(B<t\), scale all masses on the same fixed graph to a radial violating minimum as in BLOCK_SPARSIFICATION.md. This scale is larger than one since both part masses there exceed \(t\). Thus the number of sources below a fixed threshold can only decrease, so (3) contradicts the claimed counterexample at its minimizing scale.

| Face coefficient \(P\) | Row price \(K\) | Number of sources below \(Kt/P\) | Lower bound in (3) |
|---|---|---:|---|
| \(8\) | \(13/4\) | at most 2 below \(13t/32\) | \(4615/4608\) |
| \(8\) | \(72/17\) | at most 2 below \(9t/17\) | \(18/17\) |
| \(36/5\) | \(4\) | at most 2 below \(5t/9\) | \(1\) |
| \(11/3\) | \(11/3\) | at most 1 below \(t\) | \(649/648\) |

In particular any mixed cover with at most two AAB sources satisfies the block inequality with coefficient \(36/5\), and one with at most one AAB source satisfies it with coefficient \(11/3\), regardless of how many ABB sources are used. More generally \(P=18n/5,\ K=4\) works for \(n\ge2\) distinct AAB sources. A strict coefficient-eight violation therefore requires at least three sources of each path type below \(13t/32\). This strengthens the preceding stationary two-source exclusion through an order-and-deletion proof that uses no coordinate-stationarity assumptions.

A further useful consequence of the prefix shift is that if deleting A vertices of mass \(x\) leaves all AAB sources at least \(Kt/P\), then \(3D_t+PM\ge(K/2-K^2/36)t^3-Kxt^2/2\) for \(B\ge t\). At \(K=6\), loss of up to \(t/3\) from A is permitted. Equations (1) and (3) refer to the full original score, whether or not auxiliary retained graphs are used.
