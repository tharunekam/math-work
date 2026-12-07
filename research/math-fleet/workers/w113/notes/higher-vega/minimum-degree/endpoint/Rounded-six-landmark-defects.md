# Six-landmark defects when the minimum degree is rounded down

Let \(n=3k+r\), \(r\in\{1,2\}\), and \(\delta(G)\ge k\). Suppose a six-position witness violates the second neighbourhood property in a maximal triangle-free graph of positive minimum degree: every vertex is adjacent to at most two of the six positions.

## The actual witness and its complete defect budget

The six vertices are distinct. Three copies of one vertex would have a neighbor seeing all three occurrences. If a vertex \(v\) appears twice, every other vertex in the list must be adjacent to it; a nonadjacent vertex has a common neighbor with \(v\) by maximality, supplying three covered positions. But then \(v\) is adjacent to all four remaining positions. This contradicts the witness condition independently of the degree threshold.

For each landmark write \(e_j=\deg(j)-k\). Let \(n_0\) be the number of vertices that see no landmark and \(q_j\) the number that see precisely landmark \(j\). Double counting the landmark incidences gives exactly
\[
                     \sum_j(e_j+q_j)+2n_0=2r.
\]
Thus at most four vertices have incomplete landmark types. The induced landmark graph \(L\) is simple and triangle-free with maximum degree two. The landmark vertices themselves contribute deficit \(12-2e(L)\), so \(e(L)\ge6-r\). For \(r=1\) the exhaustive list of possible shapes is \(C_6,P_6,C_5+K_1,C_4+K_2\). For \(r=2\) add \(P_5+K_1,P_4+K_2,2P_3,C_4+2K_1\). This is a list of incidence possibilities, without an assertion that each is attained. When \(e(L)=6-r\), all defects occur at the landmarks themselves, all six landmark degrees equal \(k\), and every exterior vertex sees exactly two landmarks.

## An exact mass reconstruction for an induced six-cycle

Suppose \(L=C_6=K_{3,3}\setminus\{E_iO_i:0\le i<3\}\). Every complete two-landmark type belongs to the nine earlier classes: \(A_i\) sees the two even landmarks other than \(E_i\), \(B_i\) the two odd landmarks other than \(O_i\), and \(X_i\) sees the opposite pair \(E_i,O_i\). Write \(a_i,b_i,x_i^{\rm cnt}\) for their counts, \(A=\sum a_i,\ B=\sum b_i\), and \(d_j=e_j-q_j\). Directly,
\[
 k+d_{E_i}=A-a_i+x_i^{\rm cnt},\qquad
 k+d_{O_i}=B-b_i+x_i^{\rm cnt}.
\]
Put \(\eta_i=d_{E_i}-d_{O_i}\), \(\beta_i=(d_{E_i}+d_{O_i})/2\) and \(\Delta=A-B\). Then
\[
 \Delta=\tfrac12\sum_i\eta_i,\quad a_i-b_i=\Delta-\eta_i,\quad
 x_i^{\rm cnt}=\frac{a_i+b_i}{2}+k-\frac{A+B}{2}+\beta_i .
\]
One has \(|\Delta|,|a_i-b_i|\le r-n_0\) and \(\sum_i|\beta_i|\le r-n_0\), using the single exact defect budget. In particular the nine normal counts lie at \(L^1\) distance at most \(4r\) from the equal-opposite formal mass vector of total \(3k\) with parameters \((a_i+b_i)/2\) and \(k-(A+B)/2\). This formal comparison need not be a feasible nonnegative graph near an empty phase. The checker enumerates the complete integer defect budget: 79 labelled states (13 dihedral orbits) for \(r=1\) and 1,444 labelled states (155 orbits) for \(r=2\).

## A strict sparse-half region for the original rounded graph

Normalize \(t_i=(a_i+b_i)/(2n)\) and assign \(T=t_0,\ u=t_1\ge v=t_2,\ s=T+u+v,\ R_0=1/2-s,\ h_*=1/3-s,\ \epsilon=r/n\). Suppose there is a genuine edge between \(A_0\) and \(B_0\). Assume either \(q_{E_0}=q_{O_0}=0\), or \(h_*>17\epsilon/6\). If
\[
         \frac35\le6T\le\frac{39}{50},\qquad
         \frac{69}{100}\le6v\le6u\le\frac{21}{25},\qquad n\ge1512r ,
\]
then \(G\) has an ordinary floor-half with strictly fewer than \(n^2/50\) edges. No assumption on the other two diagonals, phase order, or densities between phases is needed.

Let \(U=n_0+\sum q_j\) be the total number of exceptional vertices and \(\zeta_i=\beta_i-r/3\), so that \(x_i^{\rm cnt}/n=t_i+h_*+\zeta_i/n\). For endpoints of a matching edge, their total possible ordinary off-diagonal outer adjacency is at most \(2n(u+v)\); the two centers use opposite parities. Their exceptional neighborhoods are disjoint by triangle-freeness, as are their own \(X_0\)-neighborhoods. The larger of their horizontal degrees, in counts, therefore satisfies
\[
           P\ge k-n(u+v)-x_0^{\rm cnt}/2-U/2 .
\]
Its endpoint has a normal \(X_0\)-neighbor \(z\). Under the first assumption use maximality with the opposing landmark: the only eligible common-neighbor type is \(X_0\) or a singleton attached to that landmark. Under the second assumption every outer vertex of this phase has an \(X_0\)-neighbor directly, since its total possible neighbors outside \(X_0\) are at most \(ns+|\Delta|/2+U<k\).

The normal internal neighborhood of \(z\) lies in \(X_1\cup X_2\), is independent, and has normalized mass at least
\[
 D\ge 1/3-2T+(1/3-u-v)/2-L/n
       =R_0+(u+v)/2-T-L/n,\qquad
 L=2r/3+\zeta_0/2+3U/2 .
\]
Indeed \(z\) misses all \(P\) opposite matching neighbors and has at most \(U\) exceptional neighbors. Since \(L=r/2+\beta_0/2+3U/2\) and \(\beta_0\le(2r-n_0-U)/2\), we have \(L\le7r/2\). Also \(\zeta_1\le2r/3\).

Take exactly \(s\) mass from the larger independent outer parity class. Take up to \(R_0\) from the internal neighbors of \(z\), prioritizing \(X_2\). Refill the shortfall from normal vertices in \(X_1\cup X_2\). Their own outer diagonals may be active. The available mass exceeds \(R_0\), since it equals \(R_0+1/6-T+(\zeta_1+\zeta_2)/n\) and \(\zeta_1+\zeta_2\ge-5r/3\). Each refill unit costs at most \(R_0\) on new internal edges. The outer costs per selected unit are at most \(u+\kappa/n\) and \(v+\kappa/n\) where \(\kappa\le r/2\). The shortfall over the original [matching-neighborhood bound](Unique-active-physical-neighborhood.md) increases by at most \(L_+/n\); the guaranteed cheaper mass decreases by at most \(M=(L+\zeta_1)_+\) counts. Consequently the energy bound is
\[
 E\le E_0+\frac{R_0 K+(u-v)M}{n},\qquad
 K=\kappa+L_+\le4r,\qquad M\le25r/6,
\]
where \(E_0=R_0u-(u-v)(1/6-T-(u-v)/2)+R_0[T-(u+v)/2]_+\) throughout this rectangle.

To retain the strict margin use \(a=6T,\ p=6u,\ q=6v,\ R=3-a-p-q\). After multiplying by 36, the extra term is at most \([24rR+25r(p-q)]/n\). In the zero-refill branch the derivative of the original polynomial with respect to \(p\) is at most \(-7/100\), and the derivative of the extra term is \(r/n\). The \(q\)- and \(a\)-derivatives of the complete bound are strictly negative. The maximum remains at \(a=3/5,p=q=69/100\). In the positive-refill branch both passive derivatives decrease further; reduce \(q\) and then \(p\) to \(69/100\). The original scaled bound is then at most \(819/1250\), less than the previous branch maximum \(3519/5000\), while \(R\le51/50\) throughout. Dividing by 36 proves
\[
                E\le {391\over20000}+{17r\over25n}<{1\over50}
                \qquad(n\ge1512r).
\]
The selectors describe fractional vertex masses. A concave pairwise transfer rounds to a floor-half without increasing the edge count. All selected mass belongs to the actual original graph.
