# Exclusion of all 405-edge seventeen-point restrictions

For each of the nineteen-point parameter pairs (573,125), (573,126) and (574,125), every restriction to seventeen vertices contains at most 404 ordinary triples.

Write d for outgoing row size on 19 points and define k=Σ(d−6)(d−7)/2. The exact hole counts in these three cases are 45−k, 39−k and 44−k. Since the global signed ceiling gives E−H≤536, the corresponding ranges are 0≤k≤8, 0≤k≤2 and 0≤k≤6.

At E405 on seventeen points, all outgoing rows have size at most six and their sum is at most 96. For each survivor write l=6−d' for the deficit of its seventeen-point row. Then Σl≥6. The hole count would be 20+Σ(5l−C(l,2)). On deleting two vertices, d'≥d−2. For k=0 all original d≥6 and every l≤2. At k=1 at most one original row has d=5 and all others have d≥6, so at most one deficit reaches three. At k=2 all l≤3. For 3≤k≤5 all original d≥4 so l≤4. For 6≤k≤8 all original d≥3 so l≤5.

The increasing, concave cost 5l−C(l,2) is minimized at fixed total by moving each available unit to the largest deficit with remaining capacity. It suffices to use six units. The minimizing partitions in the five cases are 2+2+2, 3+2+1, 3+3, 4+2 and 5+1. Thus H17 is at least 47, 46, 44, 43 or 40 respectively. Each bound is strictly above the corresponding full H19, which is impossible because an induced set retains only original holes.

The unrestricted E405 row and arc certificates and the rank-19 signed prerequisites are recorded in 3af5f2334db22bdc698ee3563ecb1cbb816ea913. The proof above directly uses only those caps, the fork identity, and deletion of two vertices. The exact dynamic program additionally uses the earlier E573/E574 nine-row upper bound. It independently checks every full degree histogram, both deleted row sizes and all possible surviving directed row lengths with total at most 96, maximizing fork counts. Run `node verify.js` and compare stdout with receipt.json.
