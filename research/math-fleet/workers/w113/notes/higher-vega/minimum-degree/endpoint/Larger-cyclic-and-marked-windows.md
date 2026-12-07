# Larger explicit windows for cyclic, three-color and marked-host sparse halves

The [five-cycle inverse and local-density theorem](Approximate-marked-host-inverse.md) holds under the following larger hypotheses. In every case, a half minimum at least \(1/50-2\cdot10^{-9}\) yields a deletion of less than \(9.3\cdot10^{-7}\) unordered edge mass on the original graph into a \(C_5\)-mappable graph. It follows that \(\beta_q\le(5q-2)/25\) on \(|q-1/2|\le5\cdot10^{-9}\), equality characterizes the balanced complete \(C_5\), and the same \(47d\) stability bound holds when \(0\le d\le4\cdot10^{-10}\). The true sparse-half assertion follows by taking \(q=1/2\).

* An approximate cyclic representation may have deletion mass \(\xi\le5\cdot10^{-11}\) and its weighted cyclic completion may have integrated degree shortfall \(D_K\le5\cdot10^{-18}\).
* For an arbitrary finite triangle-free graph equipped with any three-coloring, it suffices that \(D_G+2\epsilon\le10^{-55}\), where \(\epsilon\) is the original monochromatic unordered mass.
* For a partial approximate map into a finite host \(F\) in which every edge is in at most one triangle, set \(c=10^{-56}\), \(K=2+24/c\), \(N=|V(F)|K^r\), where \(r\) is the maximum number of host triangles through one vertex. With \(D_N=\lceil(N+1)^{(N+1)/2}\rceil\), a sufficient condition is
\[
 \rho+2\sqrt{D_G+2\epsilon}+\epsilon\le
        \min\{c/18,(12{,}000{,}000D_N)^{-1}\}.
\]
Here \(\rho\) is unassigned vertex mass and \(\epsilon\) is the mass of edges among assigned vertices violating the map. For marked positions, use \(\rho\le3mu+(2m+1)\kappa\) in the [integrated marked theorem](Mean-shortfall-edge-disjoint-triangle-hosts.md). The Kneser hosts \(KG(6,2),KG(9,3),KG(12,4)\) now have normal-quotient upper bounds of 174, 576 and 2,012 decimal digits respectively. The 41 residual rounded nine-slot masks admit the upper bound \(18K^3\) of 174 digits.

## Exact choice of scales

Run the [cyclic mean-deficit argument](Mean-deficit-cyclic-halves.md) with half deficit \(e=2\cdot10^{-9}\), small-site cutoff \(\gamma=5\cdot10^{-10}\), site-deviation budget \(\tau=D_K/\gamma\le10^{-8}\) and inherited half deficit \(\theta=53\cdot10^{-9}\). Breaking the small sites and symmetrizing all opposite pairs costs at most \(\xi+\gamma+5\tau\) in the half comparisons, and \(e+\xi+\gamma+5\tau<\theta\). The ordered density lower \(1/3-D_K-2\gamma-10\tau\) exceeds \(3/10\).

The heavy-shell and high-phase bounds hold with \(\theta'=\theta+2\tau\): \(399/20000<1/50-\theta-10\tau\), \(8\theta'<1/70000\), and both \((7/30+7\theta')/12\) and \((7/12)^2/24\) are less than \(1/50-\theta'\). The original seam estimate then gives \(u\le12000(8\theta+3\tau)\le681/125000<1/100\). At density \(39/100\) the correction vanishes since \(1/100+1/3+2\tau<39/100\). The monotone bound at this density is \((39/100)^2/8<1/50-\theta\), so the density is greater and the correction vanishes at the actual point. The previous proof yields \(\rho_{\rm dens}\ge2/5-20\theta\), and the total surviving full-column mass is at most \(410\theta\).

The original Andrásfai deletion is at most
\[
 \omega=\xi+\gamma+(410\theta)^2
      \le10221929/10^{16}<1.03\cdot10^{-9}.
\]
The completed image has half minimum at least \(1/50-e-\omega\). With the original [independence, density and stripping estimates](../Subthreshold-Andrasfai-recognition.md), its return deletion into \(C_5\) is at most
\[
              \omega+306(e+\omega)
                 \le9258132203/10^{16}<9.3\cdot10^{-7}<10^{-6}.
\]
The [prior inverse derivation](Approximate-marked-host-inverse.md) explicitly gives the post-stripping minimum degree, independence and density comparisons. The companion exact checker repeats these comparisons with the new constants.

For the three-color case, put \(d_0=D_G+2\epsilon\le10^{-55}\). The actual [tripartite sorting](Integrated-three-color-window.md) loses at most \(\epsilon+5d_0^{1/3}\) edges into the cyclic host, whose shortfall is at most \(d_0+10d_0^{1/3}\). Since \(d_0^{1/3}<4.7\cdot10^{-19}\), these bounds are below \(5\cdot10^{-11}\) and \(5\cdot10^{-18}\) respectively.

For the general finite host, the three independent neighborhoods in the low-codegree branch yield \(D_G+2\epsilon_{\rm three}\le(c/18)^2+6(c/18)+2c<10^{-55}\). The other branch uses only \(b\le c/18\), the determinant threshold and \(e+c/18<10^{-6}\); all original near-extremal and capacity transfers remain valid. Apply the [degree-free physical five-cycle restoration](../Mean-shortfall-local-density.md) to the resulting deletion; the local \(q\) and stability assertions use the same exact monotonicity and replenishment inequalities as the original inverse.

[Exact inequalities](verify_larger_marked_windows.mjs) · [Replay](larger-marked-windows-replay.json).
