# A bilateral bound from the number and mass of selected sources

Use the notation of SOURCE_PRICE.md and normalize \(t=1\). Let \(S=3D+PM\), \(0<K\le\min(P,6)\), and \(H(K)=K/2-K^2/36\). Assume both part masses are at least one. Call a selected AAB or ABB source *deficient* if its weight is below \(K/P\). Let \(n_A,n_B\) be the numbers of distinct deficient sources of the two types, and let \(E_A,E_B\) be the total selected-face weights with deficient source of the respective type. Then, with \(E=E_A+E_B,\ N=n_A+n_B\),
\[
 S\ \ge H(K)+(P-K/2)E-K\sqrt{NE/8}
 \ \ge H(K)-{K^2N\over32(P-K/2)}.
\tag{1}
\]
Additional nonnegative terms from nondeficient-source faces may be retained. For threshold \(t>0\), use normalized weights \(p/t\); the face masses and score in (1) are correspondingly divided by \(t^3\).

**Capping a source.** For a source \(u\) of weight \(p\), let \(m_u=\sum_{u\to b\to v}p_bp_v\). In one orientation of the prefix proof refine the accounting as follows. All original ABB faces needed by the retained graph have clipped cost at most \(K\) times their ordinary mass. For any chosen deleted A-source set, the prefix penalty is at most \(Kp/2\) per deleted source. Every retained AAB source can be converted through its sinks at total clipped cost at most \(Km_u\). The true retained B outgoing mass rather than the original one occurs in its A-row charges, and its difference costs at most the stated deletion penalty. Therefore
\[
 3D+K M_{\rm ABB}+K\sum_{\rm AAB\ sources}\min(m_u,p_u/2)\ge H(K).
\tag{2}
\]
The source choices in (2) are independent because it uses an upper bound on each retained source's original marginal. For a nondeficient source \(K\min(m_u,p_u/2)\le Pp_um_u\). For a deficient source this is at most \(K\sqrt{p_um_u/2}\). Weighted Cauchy now gives
\[
 S\ge H(K)+P E_A+(P-K)M_{\rm ABB}-K\sqrt{n_A E_A/2}.
\]
Apply that inequality in the opposite orientation as well. Average and use \(M_{\rm ABB}\ge E_B,\ M_{\rm AAB}\ge E_A\). Cauchy on the two square-root terms gives \(\sqrt{n_A E_A}+\sqrt{n_B E_B}\le\sqrt{N E}\), which proves the first part of (1). Completing the square proves the second.

For \(P=8,K=4,N\le6\), the lower bound is \(19/18\). For \(P=8,K=31/10,N\le6\) it is still strictly above one: the deficient weight threshold is then \(31/80\). For \(P=37/5,K=4,N\le6\) the lower bound is one. In particular any fixed selected cover with at most six distinct sources across both parts satisfies the mixed block inequality with coefficient \(37/5\), with no cardinality restrictions on its other vertices. Count-based consequences extend to all starting part masses: if either is below \(t\), a strict violation would have a radial violating minimum at a larger scaling where both exceed \(t\), and the number of sources below the threshold could only decrease. Combining with SOURCE_PRICE.md, an eight-coefficient violation needs at least three sources below \(13t/32\) in each part, and at least seven below \(31t/80\) in the two parts together.

More generally one may weight the two prefix inequalities by \(\theta\) and \(1-\theta\). Using row prices \(K_A,K_B\) in the indicated directions yields the lower bound
\[
 \theta H(K_A)+(1-\theta)H(K_B)-
 {n_A\theta^2 K_A^2\over8(P-(1-\theta)K_B)}-
 {n_B(1-\theta)^2 K_B^2\over8(P-\theta K_A)}
\]
when both denominators are positive. The source thresholds in \(n_A,n_B\) are \(K_A/P,K_B/P\), respectively. This is a sufficient certificate for further unequal source counts, not an assertion of the full target for all counts.
