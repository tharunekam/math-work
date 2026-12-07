# One mixed-square consequence for any number of strictly active sinks

Suppose the strictly active part of a support-minimal stationary counterexample consists of \(a\to b\to c\to d\to a\), together with any positive number of second-part sinks \(e_j\) receiving from both \(a,c\). No other strictly active vertices occur. Use the corresponding weights \(A,B,C,D,E_j\), residuals \(\alpha,\beta,\gamma,\delta,\eta_j\), \(E=\sum_jE_j\), and \(Z=\sum p_vr_v<1/2\).

Set \(q=1-\alpha-\gamma-E>0\). Let \(W\) consist of inactive first-part vertices receiving from neither \(b\) nor \(d\), and let \(w\) be its mass. Active domination shows that the second part has mass at most \(2-\alpha-\gamma-E=1+q\) and the first at most \(2-\beta-\delta+w\). The first moment consequently gives
\[
Z\ge \alpha+\gamma+E+q(\beta+\delta)-qw.
\]
The active-edge bounds give \(A\le1-\delta,\ C\le1-\beta,\ B\le1-\alpha-E,\ D\le1-\gamma-E\). Thus
\[
A\alpha+C\gamma+B\beta+D\delta\le\alpha+\gamma+q(\beta+\delta).
\]
Combining the two inequalities gives
\[
qw\ge\sum_j E_j(1-\eta_j)>0.
\]
Indeed stationary marginal nonnegativity at each sink gives \(\eta_j^2\le2(A\alpha+C\gamma)\le2Z<1\). Since \(W\) is contained in the union of the sinks' outgoing sets, the bound also gives \(q\sum_j(1-\eta_j)\ge\sum_jE_j(1-\eta_j)\), so some \(E_j\le q\).

For \(v\in W\), let \(T=\{j:e_j\to v\}\), nonempty by active domination. There are two families of alternating squares through \(v\), with active triples \(ade_j\) and \(cbe_j\), respectively. In the first family put \(T_0=\{j\in T: ade_j\text{ is ordinary}\}\). Every square indexed by \(T_0\) must use a missing pair in the link of \(v\). Either \(ad\) is chosen at cost \(AD\), or every \(j\in T_0\) uses \(ae_j\) or \(de_j\), costing at least \(\min(A,D)\sum_{T_0}E_j\). Since \(A,D,\sum_jE_j\le1\), both costs are at least \(AD\sum_{T_0}E_j\). The second family has the same bound with \(CB\), using disjoint available pairs.

Stationarity at the inactive \(v\) gives \(8M_v=6\sum_{j\in T}E_j\eta_j\). Consequently at least one sink \(e_j\) satisfies
\[
6\eta_j\ge8\bigl({\bf1}_{ade_j\ {\rm ordinary}} AD+
{\bf1}_{cbe_j\ {\rm ordinary}} CB\bigr).
\]
This is a disjunction over the sinks, and its witnessing sink can differ from the one of weight at most \(q\). No equality of sinks' full neighbourhoods or residuals is assumed.
