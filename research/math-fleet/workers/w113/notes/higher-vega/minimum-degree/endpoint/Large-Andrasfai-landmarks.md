# Large Andrásfai landmarks force an almost equitable three-colouring

Let a finite weighted triangle-free graph, or a zero-one triangle-free graphon with typical marked vertices, contain the Andrásfai graph \(\Gamma_k\) on \(N=3k-1\) landmarks. It suffices that the \(N\) landmark degrees are at least \(1/3-\gamma\), and in the graphon case that almost every actual neighbourhood meets the marked graph in an independent set. If \(\alpha\) is the independence ratio and the space permits splitting masses, there is an **exactly equitable three-part partition** in which the total unordered edge mass inside parts is at most
\[
                   (1+\alpha)(1/N+3\gamma).
\]
Before rebalancing the expected monochromatic edge cost of the circular partition alone is at most \(\alpha(1/N+3\gamma)\). One may replace \(\alpha\) by the maximum degree, or by one. For ordinary unweighted graphs of order divisible by three, the equitable sizes can be obtained by moving whole vertices. The statement allows the landmark vertices or types themselves to have negligible mass. It uses no maximality assumption.

If the landmark degrees are at least \(1/3\) and the available indices are unbounded, an atomless refinement of the graphon admits an exactly equitable three-colouring with **zero** internal edge mass. In particular this handles the unbounded-index possibility in a typical saturated \(\mathcal D_4\) sample without requiring a classification of all infinite \(\mathcal D_4\) graphs.

## The circular partition

For any physical vertex \(v\) choose a cyclic interval \(I_v\) of \(k\) successive landmark indices containing its marked neighbours. Any independent set in \(\Gamma_k\) lies in one such interval: with one selected vertex fixed at zero, the extreme offsets \(p\) to its right and \(r\) to its left satisfy \(p,r\le k-1\). If \(p+r\ge k\), the two extremes differ by an edge distance between \(k\) and \(2k-2\). The empty set can use any fixed start. Choose the first eligible start for measurability, and let \(a_v=k-|N(v)\cap\Gamma_k|\). By summing the marked degrees,
\[
             \int a_v\,dw(v)\le k-N(1/3-\gamma)=1/3+N\gamma .
\]
For an actual edge \(uv\) the two marked neighbourhoods are disjoint, hence \(|I_u\cap I_v|\le a_u+a_v\).

Partition the \(N\) possible starts into three consecutive intervals of lengths \(k,k,k-1\), after a uniformly random rotation. If two starts are separated by cyclic short distance \(h<k\), at most \(3(k-h)=3|I_u\cap I_v|\) rotations put them in the same part. Starts farther apart can never share a part. This count also holds for coincident starts. Thus the expected mass of monochromatic edges is bounded by
\[
   \frac3N\int a_v d(v)\,dw(v)\le\alpha(1/N+3\gamma),
\]
since neighbourhoods are independent. For graphons interpret the unordered edge integral with its factor \(1/2\); each deficient endpoint contributes once.

Every block of \(k\) consecutive starts has weight at least \(1/3-\gamma\): it contains all starting positions whose interval covers its last landmark, and those are exactly the \(k\) positions in question. In particular it contains every actual neighbour of that landmark. Adding the first start of the first block to the last, short block also gives such a block. Write \(z\) for the mass at this one start. The sum of the three positive deficiencies from \(1/3\) is at most \(3\gamma+z\). Move just that total mass from surplus colours into deficit colours. Each moved unit can add at most one unit of monochromatic edge mass. The expected value of \(z\) is \(1/N\). Adding the two bounds and taking a rotation at most their mean proves the assertion.

## Exact equitable colouring in the limit

For indices tending to infinity at \(\gamma=0\), choose the equitable partitions above with internal edge mass tending to zero. Their three indicators have a simultaneous weak-star convergent subsequence in \(L^\infty\), using separability of \(L^1\) on the standard probability space. The limits \(f_i\) lie in \([0,1]\), sum to one almost everywhere and have integrals exactly \(1/3\). For each \(i\), \(\int W(x,y) f_i(x) f_i(y)\,dx\,dy=0\). Indeed the quadratic integral is continuous for this bounded weak-star convergence: approximate the \(L^1\) kernel by a finite linear combination of indicator rectangles, for which convergence of the products of linear integrals suffices. Refining each point by an independent uniform coordinate and assigning its three subintervals lengths \(f_i(x)\) gives the asserted genuine measurable equitable partition on the refinement. Neither the underlying degrees nor the sparse-half minimum change on that pullback.

[Exact finite rotation and edge checks](verify_large_andrasfai_colouring.mjs) · [Receipt](large-andrasfai-colouring-replay.json).
