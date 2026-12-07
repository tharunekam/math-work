# Quantile formula and sharp edit orders near balanced bipartite local density

Fix \(579/1000<q<1\), write \(L(q)=(2q-1)/4\), and put \(e=L(q)-\beta_q(G)\) for a finite weighted triangle-free graph of total mass one. On a maximum cut write the two part masses \(a=1/2+h,\ b=1/2-h,\ h\ge0\). Let \(M\) be the missing mass across the cut, \(F\) the edge mass inside its parts, and \(m(v)\) the mass of non-neighbours of \(v\) in the opposite part. All edge masses are unordered.

For a part \(X\), let \(T_X(t)\) be the largest integral of \(m(v)\) on a subweight of \(X\) of mass \(t\). Its value is obtained by taking the largest missing degrees first, with a fractional tie allowed. As \(e\to0\), uniformly over all such graphs, put
\[
 P_q=\min\{a(q-a)-T_B(q-a),\ b(q-b)-T_A(q-b)\}.
\]
Then
\[
 P_q\ \le\ \beta_q(G)\ \le\ P_q+F,\qquad
 F=O_q(e^{3/2}),\qquad
 (1-q)h+(2q-1)M\ \le\ e+O_q(e^{3/2}).
\]
In particular \(h=O_q(e)\). **For any bipartite graph already close to the balanced complete bipartite graph, the formula is exact.** It needs only a small total missing mass; arbitrary irregular missing degrees, including isolated positive-weight sites, are allowed. The two coefficients in the linear inequality are simultaneously sharp, and the exponent \(3/2\) for internal edges is best possible.

## From local density to an optimal cut

The [large-subset stability proof](Heavy-twin-stability.md) provides a bipartition with \(O_q(e)\) missing and \(O_q(e)\) internal edge mass and part imbalance \(O_q(e)\). Thus the Mantel deficit \(\tau=1/4-e(G)\) is \(O_q(e)\), where \(e(G)\) here denotes total graph edge mass. The maximum cut minimizes \(F\), so \(F=O_q(e)\) there as well. The exact identity \(h^2+M=\tau+F\) ensures \(h=O_q(\sqrt e)\) and \(M=O_q(e)\) on this cut.

For completeness the sharper internal bound has a short direct proof. At every positive site, its degree to its own part \(d_{\rm in}(v)\) is at most its degree \(d_{\rm cross}(v)\) across a maximum cut, by moving that entire vertex. Each neighbour \(u\) in the same part misses all \(d_{\rm cross}(v)\) units of \(v\)'s cross-neighbours, by triangle-freeness. The total missing degree on that part equals \(M\), hence \(d_{\rm in}(v)d_{\rm cross}(v)\le M\) and \(d_{\rm in}(v)\le\sqrt M\). Every internal edge has an endpoint missing at least half the opposite part, since its two cross-neighbourhoods are disjoint. The mass of all such endpoints in the two parts together is at most \(4M/\min(a,b)\). Consequently
\[
                     F\le 4M^{3/2}/\min(a,b).
\]
Related global bounds in terms of the Mantel edge deficit, rather than the \(q\)-subset minimum, are part of the established quantitative Turán stability theory. [Balogh, Clemen, Lavrov, Lidický and Pfender, Making \(K_{r+1}\)-free graphs \(r\)-partite](https://doi.org/10.1017/S0963548320000590).

Testing the physical selector using all of \(A\) and fraction \((q-a)/b\) on \(B\) adds at most \(F\) to its bipartite cost. It follows exactly that
\[
          (1-q)h+h^2+\frac{q-a}{b}M\le e+F .
\]
Here \(e\) is small enough to ensure \(q>a\). Thus \(h=O_q(e)\) and \((q-a)/b=2q-1+O_q(e)\), proving the claimed joint inequality.

## Every minimizing bipartite selector saturates a whole part

Consider the graph \(G_0\) obtained by removing all internal edges, or any bipartite graph on near-balanced parts with total missing mass \(M\to0\). In a minimizing \(q\)-selector let \(x,y\) be the selected masses of the two parts, relabelled for this argument so \(x\ge y\). Suppose both parts have unused capacity. A selected vertex \(u\) in the \(y\)-part has selected degree at least \(x-m(u)\). Every available vertex of the \(x\)-part has selected degree at most \(y\). Transferring a sufficiently small amount between those sites shows \(m(u)\ge x-y\) for every selected \(u\) in the \(y\)-part. The derivative argument also holds for an originally partially selected site. Summing gives \(M\ge y(x-y)\).

As both part masses approach \(1/2\), \(y\ge q-\max(a,b)\) stays strictly positive. The selected energy is therefore at least
\[
          xy-M=\frac{q^2}4-\frac{(x-y)^2}4-M
               \ge\frac{q^2}4-O_q(M^2)-M .
\]
Filling the larger part and then the other costs at most \(a(q-a)\to L(q)\). Since \(q^2/4-L(q)=(1-q)^2/4>0\), this contradicts minimality for sufficiently small \(M\) and imbalance. A genuine minimum must saturate a full part. With the full part fixed, the exact cost of the remainder is linear in its selected weights, proving \(\beta_q(G_0)=P_q\). Restoring at most \(F\) original edge mass proves the two-sided comparison for \(G\).

## Sharp slopes and the internal-edge example

For independent choices of small \(h\ge0\) and small rational \(\eta\ge0\), take parts of weights \(a,b\), split each into the same number of equal-within-part sites, and delete a regular bipartite graph of edge fraction \(\eta\). Arbitrary real deletion fractions can be approached. Then \(M=\eta ab\) and all missing degrees on either side are constant. By the exact formula the minimum is \((1-\eta)a(q-a)\); taking the larger side is optimal since \(q<1\). Hence
\[
             e=(1-q)h+h^2+M(q-a)/b.
\]
These examples realize any prescribed nonnegative first-order mixture of imbalance and missing mass; the entire bipartition is a maximum cut, and for sufficiently small \(\eta\) the remaining bipartite graph is connected.

To see the internal-edge order, use a five-cycle with cyclically successive physical masses
\[
        s,\quad H,\quad H,\quad s,\quad s^2,\qquad H=(1-2s-s^2)/2.
\]
For small \(s>0\) the least internal mass over bipartitions is \(s^3\): any vertex bipartition leaves an edge of the odd cycle, and one can leave just an edge between \(s\) and \(s^2\). Splitting a site into twins cannot improve the best cut, since colour choices on each twin fibre can be made uniform without reducing its cut weight. The graph differs by \(O(s^2)\) edits and part-mass adjustment from a balanced complete bipartite graph. Explicitly, on the four sites \(s,H,H,s\) take sides consisting of the first and third, and the second and fourth: the only missing cross pair has product \(s^2\). The last site has weight \(s^2\); deleting all its edges and placing it on either side changes the masses by at most \(s^2\) and the edge discrepancy by \(O(s^2)\). Thus \(e=O_q(s^2)\), while the preceding upper bound \(F=O_q(e^{3/2})\) gives the reverse order. Positive rational examples yield ordinary finite blow-ups.

[Exact enumeration of physical cuts, true \(q\)-selectors and quantile identities](verify_bipartite_quantiles.mjs)

The replay checks 2,249 maximum-cut instances from the 388 labelled triangle-free graphs on five sites, 3,959 exact local minimizers (3,951 with missing edges), and four rational pentagon sharpness examples. [Integer output](bipartite-quantiles.json).
