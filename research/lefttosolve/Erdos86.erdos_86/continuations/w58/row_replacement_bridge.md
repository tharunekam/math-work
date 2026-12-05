# Canonical vacancy-price bridge

For an actual square-free \(G\subseteq Q_n\), \(n\ge2\), put \(r_i=\#\{x:\{x,x+e_i\}\in G\}\). Let \(c_{ij}\) count empty squares flagged at their root \(x\) in the ordered directions \(i,j\), with \(c_{ii}=0\). The upstream double-count conventions give \(\sum_i r_i=2e(G)\) and \(\sum_{ij}c_{ij}=\mathrm{emptyCount}(G)\).

After retaining direction set \(S\), every untouched axis has its original incidence count. Every checkerboard axis has \(2^{n-1}\) rooted incidences: flipping a transverse coordinate pairs the two values of its parity selector. An empty flag survives exactly when both directions are kept. For price \(\lambda\), the excess minus the priced vacancy count of this actual replacement graph is therefore the value at its zero-one indicator \(z=1_S\) of
\[
P(z)=\frac{\sum_i (r_i-2^{n-1})z_i}{n2^n}
   -\lambda\,\frac{\sum_{i\ne j}c_{ij}z_i z_j}{n^2 2^n}.
\]
The second denominator counts all ordered direction pairs, including the diagonal, in agreement with *VacancyPrice.lean*. The fraction relative to geometric squares is larger by the factor \(n/(n-1)\). These two normalizations have the same limit as \(n\to\infty\).

Since the two directions in a flag are distinct, this polynomial is affine in each individual coordinate. Starting from \(z_i=t\) for all \(i\), round one coordinate at a time to whichever of zero and one gives the larger value. Each rounding preserves or increases \(P\). The final indicator gives an actual square-free replacement graph \(M\) satisfying
\[
\operatorname{excess}(M)-\lambda\,\operatorname{vacancy}(M)
\ \ge\ t\,\operatorname{excess}(G)-\lambda t^2\,\operatorname{vacancy}(G).
\]
This is exactly the finite assertion named *ReplacementBound* in the canonical bridge. Uniform size-\(k\) averaging instead gives the singleton retention factor \(k/n\) and the distinct-pair factor \(k(k-1)/(n(n-1))\). Either proof is combinatorial and requires no assumptions on an optimizer.

*RowReplacement.lean* supplies the graph construction, its adjacency readback, square-freeness and the exact filtered canonical empty and opposite counts. *RowContraction.lean* handles the scalar estimate. *VacancyPrice.lean* has the conditional exact-root theorem and the easy converse. At the time of this checkpoint these sources still require their pinned compiler results. The bridge assembly must also identify the exact price of the rounded graph with \(P(1_S)\) in Lean. Even after that finite step, bounding the limiting priced objective at one half for one positive price remains the open mathematical step.
