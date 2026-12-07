# A physical half on a full-dimensional cell of Vega16 pole representative 297

Representative 297 in the original full-Vega16 price forest has owner mask 27136 and eligible core mask 7. Its normalized cone has 5,030 extreme physical rays. Follow facets 30, then 24, in the repeated vertex-to-opposing-facets subdivision. This selects a full-dimensional cell spanned by 160 of the original physical rays.

Three tables of feasible halves, with multiplicities 1, 1 and 2, suffice throughout this cell. Each table explicitly lists the 16 doubled masses chosen at each of the 160 generators. Each entry lies between zero and twice the available mass, and the selection sums to half of the original mass. The verifier reconstructs the original graph, the cone's exact physical generators, all marked subdivisions and the integer cross-cost of each pair. The 12,880 polarized inequalities certify that the weighted mean physical edge energy is at most 1/50 for every normalized point of the cell. At least one of the interpolated physical halves attains that bound.

The tables need no fixed choice of exterior neighborhood. They were discovered by allowing the selected half at one generator to respond to the neighboring generators present in the limiting energy inequalities. Verification uses the published physical half masses directly.

Run `node verify-pole-297-assignment.mjs pole-297-facets-30-24.json` from this directory. The same program accepts other explicit literal assignment packets on representative 297.

