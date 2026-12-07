# Exact projected geometry of the six pole-neighborhood cases

The unrestricted 16-vertex Vega price forest at 257a0922e492ab0989241063150ef18383086b15 has six orbit representatives 296–301 with maximum independent neighborhood I = 27136. For these regions one can keep the three core group masses T0 = w0+w1+w2, T1 = w3+w4+w5, T2 = w6+w7 and all eight exterior coordinates w8,…,w15. The file pole-aggregate-proof.json gives exact simultaneous inequalities for these eleven quantities. Membership in their closed cone is equivalent to having a physical nonnegative extension to the original sixteen coordinates.

| Forest representative | Allowed core mask U | Retained inequalities in addition to nonnegativity | Open group-half signatures |
|---|---:|---:|---|
|296|0|17|52|
|297|7|17|38,52,54,56,60,62|
|298|63|23|52,56,60|
|299|192|17|21,38,52,53,54,55|
|300|199|22|38,52,54|
|301|255|27|52|

Write R = (total mass)/2 − w(I). The six bits of a signature are indexed by the six nonempty proper subsets of the three groups, numbered by masks 1 through 6. Bit j−1 is one when the mass of group union j strictly exceeds R. Thus each row describes exactly which orders of filling whole core groups and one fractional core group to R are possible. There are 20 open signatures counting their outer representatives. Every closed-cone point is a limit of points of these open signatures: the original forest supplies an interior point, each test hyperplane is proper, and the projected cone is full-dimensional. This inclusion of ties is useful for continuous energy inequalities.

The certificate reconstitutes the original physical graph, its maximal independent sets, the ownership inequalities for I, the six initial price signatures, and their independent-cheap-fill failure inequalities. The change of coordinates appends w1,w2,w4,w5,w7 to the 11 quantities above. It is invertible over the integers before elimination. Five applications of Fourier–Motzkin pair every positive lower bound with every negative upper bound. At each step a coordinate unit row includes the implicit nonnegative constraint of the eliminated variable. Each of the 972 dropped inequalities is checked as an exact nonnegative linear combination of retained inequalities and coordinate nonnegativity. Eleven-dimensional integer positive samples and positive zero-sum alternatives then decide every one of the 384 sign systems. No numerical linear programming is needed in replay.

Run `node verify-pole-aggregate.mjs` alongside the JSON file. The command prints the companion replay receipt. The projection records attainable group and exterior masses; the internal edge costs can still depend on the five eliminated coordinates. The energy bound for representative 301 is in Pole-301.md.
