# A sparse half from local degrees on one marked Grötzsch graph

Let G be any triangle-free graph on n>0 vertices containing an induced copy of the Grötzsch graph with the eleven marks indexed as in [the closed 18/53 calculation](Closed-eighteen.md). A vertex's signature is the subset of those marks adjacent to it. The five hard signatures are 417,834,676,360,720 in cyclic order, with the least significant bit corresponding to mark zero. Put p₀=18/53 and b=999/50000.

Suppose each of the eleven marks has degree at least (p₀−ε)n. From each nonempty hard-signature class suppose there is one vertex of degree at least (p₀−ε)n. For 0≤ε<1/159 there is a physical floor-half of at most

    (b + 2491 ε/4) n²

unordered edges. These hypotheses inspect at most sixteen vertices. All other degrees can vary freely. In particular, ε=1/31137500 supplies the 1/50 conclusion with local degree threshold 10574999/31137500. The result also applies to probability-weighted finite triangle-free graphs when each displayed degree is the weighted neighbor mass, and one requires a selectable half of mass exactly one half. For that version “nonempty class” may be read as positive mass and the required representatives must be actual vertices.

As a consequence every finite triangle-free graph with minimum degree at least (10574999/31137500)n has a sparse floor-half. In the three-colorable case use the published strict-one-third corollary of Bedenknecht, Mota, Reiher and Schacht. In the non-three-colorable case extend to a maximal triangle-free graph on the same vertices and apply the marked extraction already used at 18/53. It applies since the new degree threshold exceeds 1/3. The sparse half in that supergraph has at most as many edges in G. [Published three-colorable corollary, page 3](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

## Capacity classes and the three supplies

Let x be the physical mass distribution on the 103 legal signatures. Each is independent amongst the marks. An edge can join only vertices with disjoint signatures. Use the symmetric nonnegative class matrix A with entry 1 for disjoint signatures, including the self-entry of the empty signature. Its unordered quadratic E(y)=yᵀAy/2 bounds the actual selected edge energy when a half y is spread proportionally within each class. The mark-degree rows are the masses of signatures containing each mark. The sum of masses disjoint from a representative's signature bounds that representative's actual degree. These inequalities hold in the original graph even if it is not maximal.

The previously checked supply proof gives E(y)≤b for every nonnegative class vector on each of its three admissible domains at p₀. Its tests use the eleven mark rows and the average disjointness row for the required signatures when the guard set is nonempty. This is an inequality on the whole capacity polytope. The auxiliary real vectors to which it is applied below need only satisfy these defining rows.

The [explicit reserve vectors](local-degree-reserves.json) are supported on the allowed signatures of each branch. In the adjacent-or-fewer branch all mark rows are 10/29. In the opposite-pair branch all eleven mark rows and the average of the two guards are 14/41. In the spread-triple branch all eleven mark rows and the average of the three guards are 16/47. Each row therefore has reserve above p₀ of at least σ=2/2491. When at most three hard signatures have positive mass, the [closed three-branch proof](Closed-eighteen.md) supplies a symmetry that places them in one of these branches. Every required guard is available by the stated local degree assumption.

If a normalized capacity x has all required rows at least p₀−e, mix it with the corresponding reserve vector in proportion e/(e+σ). The mixture has all required rows at least p₀, stays on the allowed signatures, and is within e/σ of x in total variation. Thus for up to three occupied hard masks the needed change in capacity is at most (2491/2)ε.

## Four and five hard signatures

For all five occupied classes the integer weights on the eleven marks and five representatives have total 150. No legal vertex receives weighted incidence exceeding 50, as checked directly on every signature. Summation contradicts the local degree hypothesis since p₀−ε>1/3.

For exactly four occupied classes, the five verified weighted incidence certificates have total weight 265 and maximum incidence 90=265p₀. In each case two of these hard signatures have incidence at most 75. The two others form an adjacent pair in the physical pentagon. Summing weighted incidences with original vertex mass shows that the total x-mass t of the first two classes satisfies 15t≤265ε.

Replace each removed four-mark class r by four equal portions on the four signatures obtained by deleting one of its marks. These are legal nonhard signatures. A mark contained in r loses only one quarter of the reallocated mass. No other mark loses mass. This operation has total variation at most t, leaves only the permitted adjacent pair, and preserves all mark rows up to an additional loss t/4. Mix with the adjacent reserve, whose surplus above p₀ equals 8/1537. The whole change in total variation is at most

    t + (1537/8)(ε + t/4) ≤ (101601/96)ε < (2491/2)ε.

Every exclusion and every single-mark deletion is verified against the actual eleven-mark incidence and the actual hard masks.

## Returning the half to the original capacities

For any matrix with entries in [0,1], if z has a half of energy at most b and TV(x,z)=d, clip that half downward to x. It loses mass m≤d and its energy cannot increase. Refill m within the available x-capacities, which is possible because x has mass one. If u is the clipped vector and v the refill, the extra energy is at most (1/2−m)m+m²/2≤m/2. Combining this with the two distance estimates gives the stated coefficient 2491/4. The argument also handles the allowed self-entry of the empty signature. Returning to individual vertices only lowers the original cost. Rounding a pair of fractional physical occupancies with fixed sum restricts the original unordered cost to an affine or concave quadratic, so successive endpoint choices preserve the bound and give a floor-half. All inequalities allow equality at the stated new threshold.

Run `node verify-local-degree-reserves.mjs`. It first executes the previous 595,268-entry Gram replay, then checks all reserve rows, all five four-class incidence systems, the five-class exclusion, the permitted replacements and the rational constants. These are finite integer certificates and a mathematical argument.
