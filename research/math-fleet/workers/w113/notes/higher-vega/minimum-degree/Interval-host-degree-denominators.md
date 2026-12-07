# Polynomial degree losses for partially occupied Vega graphs

Let \(A\) be the adjacency of a triangle-free host, and let its real rank be \(r\). In the [bounded-host subthreshold theorem](Below-one-third-bounded-hosts.md) the denominator \(D_m\) can always be replaced by
\[
      D_{\mathrm{rank}}=\max_{1\le p\le r}
             \left\lfloor\frac{(p+2)^{(p+2)/2}}{2^{p+1}}\right\rfloor .
\]
If some ordering of all but \(a\) exceptional columns of \(A\) makes the ones in **every** row a cyclic interval on the ordered columns, a polynomial bound suffices. One convenient uniform choice, for \(m\) occupied sites and \(a\ge0\), is
\[
                   D_{\mathrm{arc}}=(a+1)^{a+1}m^{a+1}.
\]
For \(a=0\) this gives exactly \(D=m\). Both properties persist upon restricting to any occupied support. The corresponding sparse-half degree condition is \(1/3-1/(12000000D)\), and the inverse and floor-degree conclusions there carry over unchanged.

Every Vega graph \(\Upsilon_i^{\mu\nu}\) has this circular-interval property after excluding at most eight exterior columns. Its core has cyclic interval neighbourhoods, the six hexagon rows see single colour intervals on the core, and the apex rows see no core vertices. Thus *all*, including nonsurjective, images into any of these hosts meet the theorem with \(m\le3i+7,\ a=8\), for example with \(D=9^9(3i+7)^9\). For fully occupied images we give a much stronger inverse-linear loss below. [Host definitions and Figure 9](https://arxiv.org/abs/2406.10745).

## Positive-height vertices and rank

Use the degree-height polytope of the bounded-host proof. At a vertex strictly between heights zero and \(1/3\), let \(S\) be the \(p\) positive coordinates. The simplex equality and \(p\) independent tight degree rows \(R\) give a nonsingular integer system with top-left matrix \(M=A[R,S]\), a column of \(-1\)'s, and bottom row \((\mathbf1^\mathsf T,0)\). The right-hand side is zero on the tight rows and one on the bottom row. The determinant formula for the height coordinate now shows that \(\det M\ne0\), since this coordinate is positive. Hence \(p\le r\). Its denominator is at most the absolute bordered determinant, denoted by \(Q\).

Changing the sign of the height column makes this a zero-one matrix of order \(p+1\). The determinant of a zero-one matrix of order \(k\) is at most \((k+1)^{(k+1)/2}/2^k\): border it with a unit corner and a row and column of ones, and turn the inner entries into \(1-2M_{ij}\); subtract the first row from each other row and apply Hadamard to the resulting determinant identity. This yields the rank bound. Height zero has denominator one.

## Interval columns and the bordered determinant

Of the \(p\) selected columns suppose \(j\le a\) are exceptional and at least one is ordinary. Order the selected ordinary columns according to their cyclic order. Replace this list by the differences of consecutive columns except for its last member, which is retained. Also subtract that last ordinary column from each of the \(j\) exceptional columns. These integer operations preserve the determinant up to sign. The simplex bottom row has its sole nonzero entry at the retained column; expand there.

The resulting \(p\times p\) matrix has \(p-j-1\) difference columns, \(j\) adjusted exceptional columns with entries of magnitude at most one, and the height column of ones. In the difference submatrix, each row has at most one \(+1\) and one \(-1\), because the original ones formed an interval in cyclic order, even after selecting a subset. This submatrix is totally unimodular. Indeed in any square submatrix a row with at most one nonzero permits induction by expansion, whereas if every row has two nonzeros all row sums are zero. Expand the full determinant in the \(j+1\) remaining columns. Each of their square minors is bounded by \((j+1)^{(j+1)/2}\), while all complementary minors have magnitude at most one. Thus
\[
                   Q\le {p\choose j+1}(j+1)^{(j+1)/2}.
\]
If all \(p\) columns are exceptional, \(p\le a\), and the general bound for the bordered system is at most \((p+1)^{(p+1)/2}\) by Hadamard. Both bounds are covered by \(D_{\mathrm{arc}}\). In particular the absence of exceptional columns gives \(Q\le p\). At the uniform full Andrásfai vertex, the regular degree \(i/(3i-1)\) has reduced denominator \(3i-1\); the linear determinant scale for interval systems cannot be replaced by a bounded constant in general, though this example lies above the capped height.

## The stronger bound when every Vega row is present

Put \(k=9i-6-\mu-\nu\). There is a positive regular weighting \(v\) on the Vega graph, with every degree \(k/(3k-1)=1/3+\zeta\), where \(\zeta=1/(3(3k-1))\). This follows from the explicit \(k\)-regular blow-up on \(3k-1\) vertices. [Łuczak, Polcyn and Reiher, *Andrásfai and Vega graphs in Ramsey–Turán theory*, the regular blow-up construction](https://epub.sub.uni-hamburg.de/epub/volltexte/2020/111861/pdf/840.pdf).

Let \(w\) be the image weights and suppose every host row of \(Aw\) is at least \(1/3-\gamma\). This holds for every surjective image when the original minimum degree has this lower bound. Mix \(w\) with \(v\) in proportion \(\lambda=\gamma/(\zeta+\gamma)\); every resulting degree is at least \(1/3\), and the total variation cost is at most \(\lambda\). By half-cost Lipschitz continuity and the [four-variant all-index Vega estimate](Above-one-third.md),
\[
       \beta(A,w)\le\frac{359977}{18000000}+
               \frac{\gamma}{2(\zeta+\gamma)} .
\]
In particular \(\gamma\le (46/17999954)\zeta\) gives a true sparse half for every physical graph mapping with these rows. This is an explicit inverse-linear loss in \(i\). If a variant has a stronger closed-degree gap \(g=1/50-M\), the same calculation permits \(\gamma\le2g\zeta/(1-2g)\). Missing rows need no bound in the polynomial result above.

[Original adjacency and bordered determinant replay](verify_interval_host_determinants.py) · [Receipt](interval-host-determinants.json).
