# Weight restrictions on selected faces and reverse rows

Normalize the coefficient-eight problem to threshold one, and let \(p\) be the stationary limit of the generic positive linear perturbation. Write \(r_v=(1-U_v)_+\), \(I_v=\sum_{w\to v}p_w r_w\) and \(g_v=(6I_v-3r_v^2)/8\). Coordinate stationarity identifies \(g_v\) with the sum of the other two weights' products over all selected faces through v. Hence a selected triple \(\{i,j,k\}\) necessarily satisfies \(p_jp_k\le g_i\), \(p_ip_k\le g_j\), \(p_ip_j\le g_k\).

Put \(K_A=3Z_A/4,\ K_B=3Z_B/4\), with \(Z_A+Z_B<1/2\). If a selected face has weights \(x\ge y\) in A and b in B, its middle lies in B and the three inequalities imply
\[
 xy\le K_A,\quad xb\le K_B,\quad x(y+b)<3/8 .
\]
Exchange parts for the opposite face type. Thus every selected face contains a vertex of weight less than \(\sqrt3/4\). The subgraph on all vertices of weight at least \(\sqrt3/4\) has no alternating square; a directed cycle in a bipartite tournament always contains a directed square by taking a shortest cycle and using any cross chord if its length exceeds four. This conclusion is a restriction on the induced orientation, without a source-count hypothesis.

## Opposite rows

For any two B vertices b,d put \(P=\{i\in A:b\to i\to d\}\), \(Q=\{j\in A:d\to j\to b\}\). Every pair \(i\in P,j\in Q\) makes an alternating square. Write \(E=\sum_{i\in(P\cup Q)\cap A_{\rm marked}}p_i\), using the A vertices strictly active in the smooth generic sequence. The pair variation \(e_b-e_d\) gives \(8M_{bd}\le3E\) on passage to the limit, where \(M_{bd}\) sums selected middle weights for faces with endpoints b,d.

Set \(k=\max(g_b,g_d)\). If \(p_i p_j>k\), neither of the two AAB faces can be selected. Thus at least one of i,j must be a selected ABB middle for the B pair. A middle i is allowed only when
\[
 p_b p_d\le g_i,\quad p_i p_d\le g_b,\quad p_i p_b\le g_d .
\]
In particular the minimum weight of an allowed vertex cover of the bipartite graph on \(P,Q\) with edges \(p_i p_j>k\) is at most \(3E/8\). Infinite cost means that the data are impossible. The coarser graph using \(k=K_A\) remains valid. All the numbers entering the more precise form come from the weighted orientation, its marked active labels and scalar residuals.

This minimum has a direct threshold evaluation. Consider \(\lambda=0\) and every distinct P weight. Select all \(i\in P\) with \(p_i>\lambda\), and all \(j\in Q\) with \(\lambda p_j>k\). Discard choices containing forbidden middles and take the least total weight of the others. Indeed such a choice hits every edge: an unselected P endpoint has weight at most \(\lambda\). Conversely, start from any allowed cover and let \(\lambda\) be the largest weight of an unselected P vertex, or zero if none is unselected. All P vertices of weight above it were selected; every Q vertex with \(\lambda p_j>k\) was selected because of a largest omitted neighbor. Thus the threshold choice is a subset of the starting cover and remains allowed. This is the weighted vertex-cover formula for this particular nested-neighborhood graph.

In particular, if all pairs \(P'\times Q'\) of specified subsets exceed k, then \(8\min(p(P'),p(Q'))\le3E\). When \(P'\cup Q'=P\cup Q\), even counting all distinguishing mass in E forces the larger side to weigh at least \(5/3\) times the smaller one. For arbitrary local marginal budgets one can also forbid a pair i,j when *both* AAB faces fail any of their three through-vertex tests. This larger bipartite graph is still subject to the weighted-cover inequality, though it need not have the threshold form.

The replay compares the threshold formula with direct enumeration of every allowed vertex subset on finite positive, tied, empty and forbidden configurations. The local inequalities constrain stationary violations; the unrestricted score inequality is still open.
