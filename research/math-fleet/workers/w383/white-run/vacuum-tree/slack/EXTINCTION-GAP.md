# A logarithmic gap below the extinction light cone

For a nonwhite bi-infinite configuration that reaches the all-white row by time t, every initial white block of length g immediately followed by a black cell obeys

    g + 5s + 1 ≤ 2t   whenever s≥1 and 2^(2s+7)≤t.

Every configuration reaching white is periodic by the finite inverse-state argument. Thus the bound applies to the maximum cyclic white gap G_t, giving 2t−G_t≥(5/2)log₂(t)−O(1). It strengthens the elementary light-cone upper bound G_t≤2t−2 by a diverging correction; it leaves the needed linear correction unproved.

Place the black cell at 0 and retain the initial row from 0 rightwards, replacing all sites to its left with white. This half-line seed agrees with the original from −g onward. Hence at time t it is white at every site at least t−g. It also has a persistent leftmost black at −t. Its finite support is confined to at most 2t−g sites.

To bound every such finite pulse, use the general left-moving edge clocks, with the initial half-line allowed arbitrary values to its right. Put K=5s, P=clock(K+2)≤2^s and H=K+8P+6. The assumed age covers 8P(H+2). Suppose all bits at moving offsets j≥K were white. Then a rightmost black exists, say at offset b<K. If the clock p through H is at most 2P, it has settled by time Hp≤t. After p more steps the actual rightmost black has moved rightwards at speed one and occurs at moving offset b+2p≤H−2. The common prefix clock requires its value there to be the same as at time t, where the site was strictly beyond the rightmost black, a contradiction. In the other clock branch, the existing two-crossing lemma produces a doubling at j≥K+2 with clock(j+2)≤8P. Its eventually black site j+2 has settled by time t and corresponds to moving offset j, again contradicting the assumed white tail.

The width of the truncated orbit's pulse is therefore at least 5s+1. Combining both bounds proves the displayed inequality. This argument uses the whole white right tail at the extinction time; the direct fast right-boundary contradiction avoids assuming the truncated input is initially finite. HalflineSupport.lean proves the needed asymmetric boundary and rightmost-signal laws, FinitePulse.lean gives the auxiliary clock and explicit age bounds, and VacuumGap.lean imposes the actual full two-sided extinction condition. Strict kernel replay is separately tracked.
