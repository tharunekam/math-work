# Uniform B lattice at a bounded threshold, with no support-size limit

For a finite weighted bipartite tournament let \(D_t=\sum_v p_v(t-U_v)_+^2\), let \(L\) be total weight, and let \(M\) be the weight of any family of path triples meeting every alternating directed square. Suppose every B weight is a positive integer multiple of \(w>0\).

* For arbitrary A weights at least \(w\), the inequality \(t^3-(t-L)_+^3\le3D_t+8M\) holds whenever \(t/w\le87/20\).
* If the A weights also are positive integer multiples of \(w\), it holds whenever \(t/w\le23/5\).

The cardinalities of both parts are unrestricted. The numerical endpoints are certificate bounds. No optimality claim is made.

Splitting each B vertex into equal \(w\)-weight twins preserves every outgoing mass, the weighted sum \(D_t\), and total weight. Lift each selected face by taking all choices of twins of its B vertices; its total weight is unchanged. An alternating directed square cannot use two twins of the same B vertex, since their directions towards both A vertices agree. Every lifted square thus projects to a square on four original vertices and is covered. We may work with \(m\) B vertices each of weight \(w\).

Normalize \(t=1\), with \(t=0\) immediate. For \(w\ge1/2\) any selected face costs at least \(w^3\) and \(8M\ge1\). An empty selected family has a pure cover. For \(0<w\le1/2\) in the asserted ranges put \(r=\lceil1/w\rceil\le5\). If \(m<r\), then \(m\le4\). Any selected AAB face has at most \(m-1\) completions; replacing it by one ABB face per completion costs at most \(m-1\) times the original since each A atom weighs at least \(w\). Hence the sharp pure-cover coefficient \(9-3\sqrt5\) gives the desired result, using \(3(9-3\sqrt5)<8\). For the remaining argument \(m\ge r\). At a reciprocal endpoint the charts can choose either adjacent \(r\) with \(1/r\le w\le1/(r-1)\); when \(m<r\) the same small-support argument applies.

Let \(d_a\) be the number of B outneighbours of \(a\). Price an ABB face through \(a\) by \(c_a=8/\max(1,d_a)\) times its weight. For a selected AAB \(u\to b\to v\), all completing \(d\) satisfy \(v\to d\to u\). All replacement ABB faces through \(v\) therefore together have priced cost at most \(8\) times the original. Keep selected ABB faces at price at most eight. Sort \(B\) by priced outgoing A mass; the first \(r\) B vertices are the prefix we keep in the proof. The usual pairwise minimum of the two middle classes gives total priced inversion cost at most \(8M\).

For \(a\), let \(E\subseteq[r]\) flag its incoming B vertices in the prefix, \(k=|E|\), and \(J\) count ordered flagged/unflagged inversions in that prefix. Each of the \(k\) flags also precedes all \(d_a-r+k\) outgoing vertices outside the prefix. Thus the A-row deficit plus the priced inversions per unit of its own mass is at least
\[
 R(E,d)=3(1-dw)_+^2+
 \frac{8w^2}{\max(1,d)}[J+k(d-r+k)],\qquad d=d_a\ge r-k.
\]
For \(d\ge r\) this is \(8w^2[k-(k(r-k)-J)/d]\), a nondecreasing function of \(d\), since \(J\le k(r-k)\) and \(rw\ge1\). It suffices to check the finite degrees \(r-k\le d\le r\).

Each supplied parameter chart gives nonnegative rational \(q_i,y_i\) such that \(R(E,d)\ge w\sum_{i\in E}q_i\) for every prefix subset and finite degree, and \(w\sum y_i\ge1\). For arbitrary A weights, \(y_i\le q_i-q_i^2/12\), which implies \(3(1-V)_+^2+q_iV\ge y_i\) for every \(V\ge0\). On the integer lattice it suffices that this holds at \(V=jw,\ 0\le j\le r\): beyond \(r\) the residual is zero and \(q_iV\) is nondecreasing. Weight the A-row budgets by \(p_a\) and sum. Their charge is \(w\sum_i q_i U_{b_i}\); adding the \(r\) B deficits gives \(3D_1+8M\ge w\sum_i y_i\ge1\), enough even when \(L<1\).

Run `node verify_lattice_prefix.mjs` beside `lattice-prefix-charts.json`. The independent signed-BigInt checker verifies 275 continuous charts and 302 discrete charts. It tests every quadratic at its endpoints and possible interior minimum, validates positive-part walls, and checks complete parameter coverage. Counts and strict margins are in `lattice-prefix-result.json`.
