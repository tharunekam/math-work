# Covering by a growing number of algebraic curves

Let \(0<\delta<3/14\) be fixed. If \(n\) sites are covered by \(M\le n^{3/14-\delta}\) lines of arbitrary slopes, then \(R\ge(5/8-o(1))n\). If the covering contains no pair of perpendicular lines, the same conclusion holds for \(M\le n^{1/4-\delta}\), with \(0<\delta<1/4\) in this version. The error terms are uniform over the lines, all their slopes and the sites.

More generally, let \(d\ge1\) be fixed and let \(M\le n^{3/14-\delta}\) nonzero real plane polynomials of degree at most \(d\) cover all the sites by their zero sets. Then \(R\ge n/2-O_{d,\delta}(1)\). For any fixed \(\eta>0\), if \(R\le(5/8-\eta)n\), all sites must lie on a single circle together with at most its center, for sufficiently large \(n\). When there is no perpendicular pair among all linear irreducible components, \(M\le n^{1/4-\delta}\) suffices. These cover assumptions allow the curves and their coefficients to vary arbitrarily with the configuration.

## Lines with unrestricted slopes

In seeking the bounds, assume \(D\le 2n\); larger \(D\) already gives \(R>3n/2\). A richest covering line \(\ell\) contains \(h\ge n/M\) sites. Consider a covering line of population \(w\) which is neither parallel nor perpendicular to \(\ell\). The distinct-distance estimate for two such lines gives \(D+1\gg\min\{(hw)^{2/3},h^2,w^2\}\), allowing their intersection point to be in both sets. If \(h\gg\sqrt n\), it follows that \(w=O(n^{3/2}/h)\): the alternative \(w=O(\sqrt n)\) also satisfies the displayed upper bound because \(h\le n\). The two-line result is due to Sharir, Sheffer and Solymosi; it is also the line case of the Pach–de Zeeuw two-curve theorem. [Pach and de Zeeuw](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/distinct-distances-on-algebraic-curves-in-the-plane/0C7AC997A40A263E521284A61804CE46)

If the line is perpendicular to \(\ell\), the application of the convex sumset estimate in Raz–Roche-Newton–Sharir gives \(w\ll^*(n/h)^{11/3}\), uniformly in the intercept. Their proof takes \(h\) marked base abscissae \(A\), with origin at this intersection, and the \(w\) abscissae of the perpendicular row. Both \(A-A\) and the sums of the two squared-coordinate sets have size \(O(n)\), and their Theorem 4 gives \(h^{11}w^3\ll^*n^{11}\). The star hides only polylogarithmic factors. [Raz, Roche-Newton and Sharir, pp. 5–6](https://arxiv.org/abs/1410.1654)

In total at most \(k\ll^*M^2\sqrt n+M^{14/3}\) sites have to be discarded to place the rest on lines parallel to \(\ell\). The first term uses \(M n^{3/2}/h\), the second \(M(n/h)^{11/3}\). For the specified \(M\), this is \(o(n)\). If perpendicular lines are absent the second term vanishes. The \(n_0=n-k\) retained sites are covered by at most \(M=o(n^{1/4})\) parallel lines. Apply the outsider form of [the foreign-edge transfer](FOREIGN_EDGE_CHARGE.md). In particular the stronger lower bound keeps the squared populations of the retained parallel rows:
\[
 R\ge(5/8+\tfrac14\sum_i(w_i/n_0)^2)n_0-O\bigl(n_0(M^4/n_0)^{1/7}+\sqrt{n_0k}\bigr).
\]
The calculation also applies if only \(n-o(n)\) sites were originally covered by these lines, by adding the others to the outsider count.

## Bounded-degree covers

Factor the \(M\) polynomials. There are at most \(dM\) nonconstant real irreducible components. An irreducible component with real locus other than a line or circle carries \(O_d(n^{3/4})\) sites under \(D\le2n\), by the one-curve theorem of Pach and de Zeeuw. Fix a sufficiently small positive \(\gamma\) such that \(dM n^{3/4+\gamma}=o(n)\); either growth hypothesis on \(M\) permits this. If some circle contains \(n^{3/4+\gamma}\) points, the [concentric inverse theorem](../circle-palette-density/THREE_QUARTERS_CIRCLE.md) applies. Under \(R\le n\), its prior absolute-density consequences yield \(R\ge n/2-O(1)\); when a second positive radius is present they yield \(R\ge3n/4-O(1)\). Without such a rich circle, the union of every nonlinear component, including all circles, contains only \(o(n)\) sites. The remaining \(n-o(n)\) sites lie on at most \(dM\) lines, and the preceding line argument forces \(R\ge(5/8-o(1))n\). These two alternatives prove both claims.

All references here concern the ordinary mathematical proofs. The growing-cover and full Euclidean conclusions have no stock Lean kernel receipt in this packet.
