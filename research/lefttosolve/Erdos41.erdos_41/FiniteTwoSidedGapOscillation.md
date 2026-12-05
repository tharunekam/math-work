# Two-sided gap oscillations with full logarithmic amplitude

For every fixed D₀ and all sufficiently large k, let 0=a₁<⋯<a_k be an integer B₃ row with a_i≤D₀i³. A factor-F peak means three ordered gap indices i<j<l for which g_j≥F max(g_i,g_l), where g_i=a_(i+1)−a_i. A factor-F valley means g_j≤min(g_i,g_l)/F.

* There are Ω(D₀; log k/log log k) pairwise disjoint rank intervals, each containing a factor-c(D₀)log k peak or valley. Each interval has largest-to-smallest index ratio bounded by (log k)^C(D₀).
* For every fixed 0<θ<1 there are Ω(D₀,θ; log k) such disjoint intervals with factor c(D₀,θ)(log k)^θ. Their index ratios are bounded by a constant depending only on D₀ and θ.

Here Ω(D₀; f) denotes at least a fixed positive multiple of f depending on D₀. The argument uses a sequence of distinct one-sided drops, rather than bounding the two sides of each individual drop separately.

## Packing the one-sided drops

The harmonic estimate of FiniteLocalGapDrops.md supplies N≥c(D₀)log k dyadic scales m with an earlier gap U and a later gap V in [m/2,4m−1], U≥TV, where T=c'(D₀)log k. Select one exponent class modulo six to make [m/4,8m−1] disjoint; this costs at most a factor six. Index the retained windows in increasing rank and put b_i=m_i². In both the left exterior block [m_i/4,m_i/2−1] and the right block [4m_i,8m_i−1], the minimum is ≤C b_i and the maximum is ≥c b_i, for fixed C=C(D₀), c>0. The first assertion uses a_(8m_i)≤D₀(8m_i)³ and the block length. The second uses the local cubic diameter lower bound for every block of row entries.

Fix 2≤λ≤T/2 and target factor F=T/λ. A window with U_i≥CF b_i supplies a peak flanked by two exterior minima. A window with V_i≤c b_i/F supplies a valley flanked by exterior maxima. Hence any window without this immediate conclusion has

    c λ < U_i/b_i < C T/λ.

For successive such windows, if U_(i+1)≥F V_i, then U_i,V_i,U_(i+1) give a factor-F valley in the union of their containing rank interval. Otherwise U_(i+1)<F V_i≤U_i/λ. Since b_(i+1)≥b_i, the normalized high U_i/b_i decreases by a factor greater than λ.

It follows that every group of L=3+ceil(log(max(1,(C/c)T))/log λ) consecutive windows contains a factor-F peak or valley: a string of L failures would force the normalized high below its indicated lower bound. Partition into consecutive disjoint groups of size L. For N≥4L there are at least N/(2L) groups. Their containing rank intervals are disjoint. The sum of the logarithms of their largest-to-smallest rank ratios is at most log k by telescoping. Therefore at least half have logarithmic rank ratio ≤4L log(k)/N=O(D₀;L).

Taking λ=2 gives L=O_D(log log k), factor T/2 and rank ratios at most exp(O_D(log log k)). Taking λ=T^(1−θ) gives L=O(D₀,θ;1), factor T^θ and bounded rank ratios. This gives the two assertions. Neither requires one common infinite row across all lengths.
