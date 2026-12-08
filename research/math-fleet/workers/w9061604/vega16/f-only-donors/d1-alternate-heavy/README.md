# The 13-vertex alternate-heavy donor

Let G be the 28-edge subgraph of Vega16 induced on original labels **1 through 12 and 14**, with mask **24574**. Give G nonnegative real vertex weights of total mass one. If its set **{1, 2, 3, 4, 5, 6, 7, 9}** has mass at least 1/2 and each independent set has mass at most **71/200**, there is a dominated half of mass 1/2 and ordered edge energy at most 1/25. The proof covers arbitrary asymmetric weights and uses no reordering or graph symmetry.

The four maximal F-only source masks **61439, 63487, 65023 and 65279** have maps to G that carry the original active core into the designated heavy set. Together they contain **276 distinct** of the 554 coarse F-only supports. The fiber lift and registered mask rounding therefore apply on any of those supports when the source independence number is at most 71/200, or a particular pushforward satisfies this bound. A fully positive weighting on G in the displayed vertex order is **(118,118,66,118,65,118,118,53,65,53,1,54,53)/1000**. Its heavy mass is 393/500 and its maximum independent mass is 71/200.

## Exact proof

The certificate splits the weight polytope once and proves the two resulting closed cells using the quadratic argument from the 11-vertex star. The two cells use 3 and 6 feasible mask-and-pivot half-weightings, respectively. In each cell their mixture's ordered energy is bounded by 1/25 through a nonnegative sum of products of linear inequalities and coordinate monomials. The proof uses the 20 maximal independent sets of G, the heavy inequality, normalization, nonnegativity and the indicated split. [Plain JSON certificate](alpha-71-200.json) · [Exact receipt](alpha-71-200-receipt.json) · [Independent verifier](../verify_rlt.py) · [Source maps](../maps.json)

Run the following from this directory.

```sh
python3 ../verify_rlt.py --mask 24574 --heavy 1,2,3,4,5,6,7,9 --alpha 71/200 --certificate alpha-71-200.json
```

The certificate's SHA-256 is `d3155ce2aac495e4fe557c6d4b2b9cea3079fd88460cb5d8f555a047367a6fd7`. The interval **71/200 < α ≤ 2/5** remains open for this donor. W9061604 owns this research scope. The registered 16-vertex target remains under W9061605. [Integration and previous results](../README.md)
