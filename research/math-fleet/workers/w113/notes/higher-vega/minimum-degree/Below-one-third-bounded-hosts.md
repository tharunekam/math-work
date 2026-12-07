# Explicit subthreshold sparse halves for every bounded triangle-free host

Fix a positive integer \(m\) and set \(D_m=\lceil(m+1)^{(m+1)/2}\rceil\). If a finite triangle-free graph \(G\) admits a homomorphism into a triangle-free graph on at most \(m\) vertices and
\[
            \delta(G)/n\ \ge\ 1/3-\frac{1}{12000000D_m},
\]
then \(G\) has a sparse floor half. If every floor half spans at least \((1/50-1/1000000)n^2\) edges, \(G\) itself maps to the five-cycle. The equality graphs are again precisely the balanced complete five-cycle blow-ups with even part sizes, among the graphs meeting the host assumption. These statements hold with the corresponding physical half and degree inequalities for positive real vertex weights.

In particular \(\delta(G)\ge\lfloor n/3\rfloor\) suffices throughout this class whenever \(n\ge8000000D_m\). The result also handles growing host orders whenever this explicit inequality holds. The loss below one third is a uniform worst-case guarantee for all hosts of order \(m\).

## Recovering exact degree constraints on a nearby weighting

Restrict the image to the \(h\le m\) occupied vertices, with triangle-free adjacency matrix \(A\) and probability weights \(w_i\). Complete between eligible fibres. The host degrees are at least the actual degrees. Put \(\gamma=1/(12000000 D_m)\). The point \((w,1/3-\gamma)\) belongs to the following compact polytope in \(h+1\) coordinates:
\[
    \sum_i y_i=1,\qquad y_i\ge0,\qquad 0\le d\le1/3,\qquad Ay\ge d\mathbf1 .
\]
At a vertex with \(d<1/3\) the upper-height constraint is inactive. Its coordinates solve an invertible square system of \(h+1\) rows, with integer coefficients and integer right-hand sides. The row norms are at most \(\sqrt{h+1}\), so Cramer's rule and Hadamard's inequality bound the denominator of \(d\) by \(D_m\). In particular \(1/3-d\ge1/(3D_m)\).

Express \((w,1/3-\gamma)\) as a convex combination of the vertices. The combined coefficient \(t\) of vertices below the top face satisfies \(t\le3D_m\gamma\le1/4000000\). Thus there is a probability vector \(w^*\) on the top face with \(Aw^*\ge\mathbf1/3\) and \(\|w-w^*\|_{\mathrm{TV}}\le t\), by renormalizing the coefficients of the top vertices. Some originally positive coordinates can vanish.

The half minimum on a fixed finite graph is \(1/2\)-Lipschitz in total variation of the capacities. To see this, clip a selected half to the smaller capacities. At most the total variation in mass was removed. Replace it from available capacity to restore the half; the cost of adding mass \(r\) to a subweight of mass \(1/2-r\) is at most \(r(1/2-r)+r^2/2\le r/2\). Interchange the two weightings for the reverse comparison.

## Recovering the original graph

It suffices to consider \(\beta(G)\ge1/50-1/1000000\). Completing its image to the weighted host preserves this lower bound. By the Lipschitz estimate its new weighting \(w^*\) has
\[
        \beta(A,w^*)\ge 1/50-1/1000000-t/2>1/50-1/800000.
\]
On the positive coordinates of \(w^*\) the graph is finite, triangle-free, and meets the exact closed degree floor. The [closed one-third theorem](Closed-one-third.md) therefore maps this entire positive support into the five-cycle. The original mass of all omitted coordinates is at most \(t\). Deleting the edges of \(G\) incident to those fibres costs at most \(t\). The remaining graph maps into the five-cycle, allowing isolated vertices to be put in any class.

The [one-sided edit recognition lemma](One-sided-edit-neighbourhood.md) applies with \(\varepsilon=1/1000000\) and \(\xi\le t\). Their sum is at most \(1/800000\), and the actual minimum degree is greater than \(3/10+155/800000\). This recovers a five-cycle homomorphism on every original vertex, including the omitted fibres. The known arbitrary-weight five-cycle upper bound then gives \(1/50\). The five-part estimates applied at the actual deficit give the equality and stability statements.

For a particular host, replace \(D_m\) by the largest absolute determinant of a full-rank active subsystem below height \(1/3\), or replace \(1/(3D_m)\) by the actual smallest positive gap between \(1/3\) and any vertex height. Either change follows from the same convex decomposition.
