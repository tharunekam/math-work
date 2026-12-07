# An affine bound from the rank-seventeen frontier

Write E for ordinary triples, A for arcs, H for nonfork holes, and F=E−H. The scalar rank-seventeen thresholds are H≥30 if (E,A)=(403,100) and H≥32 if (E,A)=(404,99). The two thresholds and the existing inequalities E+A≤503 and F≤377 give

    7E+5A−H ≤ 3291.

Indeed set t=404−E and l=503−E−A. If l=0 then the two possible (E,A) classes above satisfy H≥32−2t. Otherwise, at E≤404, F≤377 yields H≥27−t≥32−2t−5l. At the remaining ordinary maximum E405, A≤96 implies l≥2, and the same F inequality suffices. All counts in the argument are integers.

For each of the eighteen vertex deletions, count ordinary triples and holes fifteen times and arcs sixteen times. Dividing the resulting inequality by five and rounding down gives the unconditional order-eighteen bound

    21E+16A−3H ≤ 11847.

In particular, at E484/A112 one has H≥37. Its eighteen outdegrees d have sum 112 and satisfy H=38−Σ(d−6)(d−7)/2. Consequently H=38 gives fourteen sixes and four sevens. At H=37 the sole exceptional row is a five or an eight, giving either one five, twelve sixes and five sevens, or fifteen sixes, two sevens and one eight. This last arithmetic needs no upper bound on a row size.

These three numerical possibilities are necessary conditions. Attainment of any one requires an actual template.
## Finite rank-17 thresholds

Run `node replay.cjs` with Node 18 or later. The proof uses only unconditional complete-family bounds at ranks at most twelve, plus F17≤377 and the previously proved rank-17 equality classification for the final affine transfer. The histogram census covers all integer partitions of A into seventeen outdegrees whose hole counts satisfy F17≤377. There are 31 at E403/A100 and 96 at E404/A99. Of these, 26 and 80 respectively violate the proposed lower hole bound. The universal J inequality (2e22bf388e486871bf48538a1845c91a5c817db2) together with the already checked twelve-point plane (58147eaf5215f12797ab4a7ddbbd4f31670123a7) excludes 96 directly. The other ten use the certified eleven- or twelve-subset planes in planes.json. The separate enumeration in replay.cjs treats each restricted degree sequence, checks all its possible E above the proposed plane, and rejects any unaccounted one. Each term in a transferred row plane has multiplicity choose(d,j) choose(n-1-d,r-1-j); ordinary triples are counted choose(n-3,r-3) times. The classes with H≥the thresholds remain possible here. Near-maximum small-rank compatible row prerequisites are in 13c53bb643f55d0b549cc2ec4f0ac424bb224410 and 6735f5b9160c6ac48c53700d6406ec06572765da, and the unrestricted small-rank inputs used for the twelve-point plane are listed in its README. No conditional blank-pair or minimum-full-outdegree assumptions enter the ten planes. The score frontier E17+A17≤503 with equality only at the two listed points follows from the exclusions in b349edb001523a01770569540eb13fb2218475ae, 923034e6dd275391efd4140fdc82448c90b2d1c3, 4fe28b6b09859dc94f22880f4e610011d573e8ce and the earlier 907 bound (44fd044d7ffa6f48ea974462badea821baff0709).
