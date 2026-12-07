# Strict subcones of the three remaining 24542 price regions

In the twelve-site Vega graph with physical mask 24542, select physical vertex u=10 or u=14. Write S for the total mass, e for its mass, m for the least of the other eleven site weights, and D for the total mass of its neighbors. The minimum unordered edge mass of a half satisfies

    M(w) ≤ (10(S−e)−6m)²/5000 + eD/2.

Delete u. The remaining graph maps injectively to the cyclic Andrásfai graph A₄. In increasing physical-site order the images for deletion 10 are [0,1,3,4,7,8,6,10,5,9,2]. For deletion 14 they are [0,1,3,4,7,8,5,9,2,6,10]. The target cyclic differences are 4, 5, 6 and 7 modulo 11. The quantitative A₄ theorem in *Andrasfai-rigidity-and-eleven-site-deletions.md* at 49ef5bba309c8787d8b4f46188bda5060ab80502 gives a half of the remaining mass with unordered cost at most (2(S−e)−6m/5)²/200. When m=0 the same expression follows from the general upper bound. On the original graph, retain that half and put e/2 at u. All coordinate boxes hold, the mass is S/2, and the contribution of the added incident edges is at most eD/2.

If the maximum independent mass is at most 2S/5 and 0<7e≤m, the bound is strictly below S²/50. Normalize S=1 and put t=e+3m/5. Triangle-freeness makes the neighborhood of u independent, hence D≤2/5. Since m≤1/11, the hypotheses imply 26e/5≤t≤26/385. It follows that t(2−t)≥(26/5)(744/385)e>10e≥25eD. Substitution in (1−t)²/50+eD/2 gives the claim.

These strict subcones have full dimension in all three outstanding signed regions. The points below satisfy every nonzero defining row strictly as well as 7e<m. Weights follow increasing physical site order 1,2,3,4,6,7,8,9,10,11,12,14.

| Original region | Deleted site | Integer weights | Normalized upper bound |
| --- | --- | --- | --- |
| 7 | 14 | 8,8,8,8,8,8,9,8,9,8,8,1 | 98863/5175625 |
| 85 | 10 | 31,25,16,32,16,25,33,17,2,17,25,25 | 143137/7260000 |
| 87 | 10 | 25,16,21,25,16,16,22,16,2,16,27,22 | 77209/3920000 |

Run `node verify-small-fibre-subcones.mjs` from this directory to verify the physical graph maps, all signed inequalities at the displayed points, and the rational bounds. The full regions 7, 85 and 87 retain open portions.
