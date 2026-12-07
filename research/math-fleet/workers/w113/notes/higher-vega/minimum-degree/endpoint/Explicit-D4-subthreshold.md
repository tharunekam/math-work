# An explicit degree neighbourhood for all finite strong Brandt–Thomassé hosts

Every finite triangle-free graph \(G\) having a maximal triangle-free completion \(H\) with property \(\mathcal D_4\) has a sparse half whenever \(\delta(G)\ge(1/3-10^{-270})|V(G)|\). For this statement \(\mathcal D_4\) means that for each \(1\le m\le4\), every \(3m\) positions, with repetitions allowed, have \(m+1\) positions with a common neighbour. There is no restriction on the order or on the Andrásfai or Vega index of the completion. Positive finite vertex weights give the same true-half conclusion with minimum weighted degree \(1/3-10^{-270}\) on \(G\) and with the same unweighted combinatorial completion. By monotonicity it suffices to treat \(H\).

A second sufficient condition, independent of \(\mathcal D_4\), is that \(G\) itself has the indicated degree and contains the Andrásfai graph \(\Gamma_K\) for \(K=10^{264}\). The relevant inequality on the landmark set and the circularization below use only its actual edges. This large-landmark case also gives an exact five-cycle map whenever its half minimum is at least \(1/50\).

## A robust equitable three-part reduction

Let \(\epsilon=10^{-270}\). By the [rotation and rebalancing lemma](Large-Andrasfai-landmarks.md), the presence of \(\Gamma_K\) yields three classes of mass exactly \(1/3\) with total internal edge mass
\[
         m\le(1+\alpha)\big((3K-1)^{-1}+3\epsilon\big)
              \le2\big((3K-1)^{-1}+3\epsilon\big)<10^{-264}.
\]
Finite vertices may be split into twins to obtain exact masses, which preserves their degrees and the physical fractional half minimum. Delete the monochromatic edges. Let \(h=10^{-132}\) and mark all vertices whose lost degree exceeds \(h\). Their mass \(b\le2m/h<2\cdot10^{-132}\). Temporarily set the marked weights to zero and rescale the other weights upward separately in each colour to restore mass \(1/3\) there. There is positive good mass in every colour since \(b<1/3\). The weight change is \(b\) in total variation. Thus each retained vertex in the resulting tripartite graph has degree at least \(1/3-e\), with \(e=\epsilon+h+b<4\cdot10^{-132}\).

Apply [the single tripartite block lemma](Rounded-vanishing-circular-approximation.md) to these three parts: the nominal degrees are each \(1/3\) and sum to their total mass. After deleting at most \(6e^{1/3}\) in reordered weights the graph maps to a finite ordered sequence of six-cycles. Return to the original weights. The surviving good vertices were scaled up, so those same deletions on the good-good pairs cost at most the preceding amount. Delete all edges incident with marked vertices and place the isolated vertices anywhere. The original graph, after deleting total unordered mass at most
\[
              \xi=m+b+6e^{1/3}< 2\cdot10^{-43},
\]
is now a subgraph of a cyclic host \(C\). On the original weights its mean degree shortfall satisfies \(D(C)\le\epsilon+2\xi<10^{-42}\), since every original vertex had degree at least \(1/3-\epsilon\) and each deleted edge is charged at both ends. Also \(\xi<10^{-42}\). The [explicit cyclic mean-shortfall theorem](Mean-deficit-cyclic-halves.md) gives a true sparse half, and gives a five-cycle map if the half minimum is at least \(1/50\), since the original minimum degree is greater than \(31/100\). In the split-vertex construction aggregate the final selected weights along each original fibre. For the map, choose one positive-weight representative of each fibre; all original edges joined all representatives before the deletions, and the theorem's restored map is on that original graph.

## Bounded indices and the structural alternative

By Łuczak–Polcyn–Reiher's finite strong Brandt–Thomassé theorem a maximal triangle-free finite \(\mathcal D_4\) graph is a proper finite Andrásfai or Vega blow-up. [Strong Brandt–Thomassé theorems, Theorem 1.3](https://arxiv.org/abs/2406.10745). All Andrásfai-mappable graphs have sparse halves without a degree condition, by the [circular interval bound](../Five-cycle-stability.md). For a Vega image all host sites in a proper blow-up are occupied, so the entire row system inherits the minimum degree. If the index \(i>K\), the core contains \(\Gamma_{i-1}\) even when its optional vertex was removed. Successively restricting its three core intervals gives an embedded \(\Gamma_K\) by [the landmark reduction](Graphon-saturation-and-witnesses.md). The preceding argument applies to the full physical graph.

For \(3\le i\le K\), the [hybrid all-index certificate](../strengthened-degree/Hybrid-Vega-degree-gap.md) tolerates every row down to \(1/3-[29997(3k-1)]^{-1}\), where \(k=9i-6-\mu-\nu\). Indeed \(29997(3k-1)<809919K<10^{270}\). The prescribed \(\epsilon\) therefore suffices for all four deletion variants. For \(i=2\) use the [fixed-host below-threshold theorem](../Below-one-third-bounded-hosts.md) on the occupied finite image (at most thirteen sites), or mix by its positive regular weighting of degree \(k/(3k-1)>1/3\) directly. In the latter proof the closed-degree cap on every variant is at most \(119939/6000000\); the mixing weight is at most \(3(3k-1)\epsilon\), and clipping and refilling its half costs at most half this weight. Here \(k\le12\), so the remaining explicit gap exceeds the correction. This completes the proof for every finite \(\mathcal D_4\) completion.

The [tight induced six-cycle branch](Explicit-tight-six-subthreshold.md) has a separate explicit estimate and can occur without \(\mathcal D_4\). The general [mean-shortfall theorem](../Below-one-third.md) covers all finite triangle-free graphs with an existential constant; the present numerical value is certified on the branches just proved.

[Exact constant comparisons](verify_explicit_d4.mjs) · [Output](explicit-d4-replay.json).
