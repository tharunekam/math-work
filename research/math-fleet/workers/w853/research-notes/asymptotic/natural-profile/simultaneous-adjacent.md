# Independent simultaneous adjacent exchanges from natural band order

At every \(n\ge1000\), take any set \(S\subseteq\{1,\ldots,n-2\}\) with no consecutive members and independently choose \(0\le t_d\le1\) for every \(d\in S\). In the path matrix give bands \(d,d+1\) weights \(d+t_d,d+1-t_d\) respectively. Every partial derivative of the permanent with respect to the chosen coordinates is strictly positive, throughout the closed cube. In particular every nonempty collection of disjoint adjacent transpositions, applied simultaneously to the natural order, strictly increases the permanent. There are \(F_n\) distinct endpoint permutations including the identity (\(F_1=F_2=1\)), since these are the matchings on a path with \(n-1\) vertices.

Use the notation and proof of scaled-adjacent-exchange.md (ad0e3bbbddb7450e94b689232674e43691e3f18a), including its five natural profile constants for \(n\ge1000\). The following are all changes required to treat the entire cube.

Write \(A\) for the normalized interpolated matrix and \(B=\mathrm{diag}(a)A\mathrm{diag}(a)\). At fixed \(j\), the column sum differs from \(n\) by
\[
 h_j=(a_j/n)\sum_{d\in S}t_d(a_{j-d}-a_{j-d-1}+a_{j+d}-a_{j+d+1}).
\]
The edges in this sum are all distinct, across the positive and negative directions as well as across \(d\). Since the nonnegative symmetric unimodal profile extended by zeros has total variation at most \(2m\), we retain the pointwise bound \(|h_j|\le h:=2m^2/n\). This gives \(\sum_{j<n-1}|h_{j+1}-h_j|\le4m^2\). Absolute perturbations have size at most \(a_i a_j/n\) at each matrix entry, so each column has absolute perturbation sum at most \(mT\), where \(T\) bounds the mean scale. Thus the perturbed-column absolute difference bound is \(W=4mT\) and the common-mass estimate at deletion depth \(r\) becomes
\[
 K_r=(n\kappa-2mT-rb)/(n+h).
\]
The entry cap \(b=b_0+m^2/n\) is unchanged. At the target band pair \(d\in S\) the adjacent entries are still \((d+t_d)/n,(d+1-t_d)/n\), so \(H=m^2+mv\) also applies. The starting insertion estimate at depth 65 is unchanged: the two-copy order-statistic bound holds in every disjoint two-label block separately, since no values cross between these blocks.

All other steps of the single-coordinate argument remain valid for each fixed \(d\in S\). The loss bound divided by the least scaled single-deletion permanent is now
\[
 (g_1^2-1)m(m-l)+\frac{g_1^2}{1-(h+b)/n}
 \left[\frac{g_2+1}{2n}(HV+4m^4)+\frac{g_2-1}{2}VW\right].
\]
The exact-fraction checker at the worst order \(n=1000\) gives \(g_1<1.014023897,\ g_2<1.019301789\), loss below \(1.119385995\), and baseline \(l^2=1.155625\). The partial derivative is therefore positive for every finite choice of \(S,t,d\) in the stated domain. Increasing any nonempty set of coordinates gives a strict increase by integration.
