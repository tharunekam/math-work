# The circular chromatic numbers of all induced subgraphs of the original Vega16

Exactly **63,068** of the 65,536 labelled physical supports of Vega16 map to an Andrásfai graph. Every one already maps to A₄. The other **2,468** supports are precisely the sets containing a nine-vertex induced subgraph of one of two isomorphism types. The two types are the original Vega13 masks 2037 and 2041, with 14 and 13 edges respectively. They have 58 and 34 induced copies in Vega16, represented by the original sixteen-site masks 16201 and 16209.

The 63,068 supports have **45 maximal members** under inclusion. The first ten have 14 vertices and require A₄. Each of the remaining 35 maps to A₃ and requires at least that index; three have 14 sites and 32 have 13. The 35 contain 8,284 supports outside the ten previous domains. An arbitrary triangle-free graph whose positive weights admit a homomorphism into one of the 45 domains inherits the sparse-half inequality and its equality criterion. Every edge in each physical map is checked against the original 16-by-16 adjacency. [Source Vega16](https://github.com/tharunekam/math-work/commit/bac67835c58b4004518adc79ef1bef5bb8550577) · [All-weight circular host theorem](https://github.com/tharunekam/math-work/commit/49ef5bba309c8787d8b4f46188bda5060ab80502)

## Exact spectrum

The following counts are disjoint. The empty graph is listed separately. Nonempty edgeless graphs have circular chromatic number one by convention.

| Circular chromatic number | Number of original labelled supports |
|---|---:|
| Empty graph | 1 |
| 1 | 442 |
| 2 | 27,594 |
| 5/2 | 27,828 |
| 8/3 | 7,047 |
| 11/4 | 156 |
| 3 | 2,255 |
| 4 | 213 |

For d≥1 the graph A_d is the circular clique on 3d−1 labels, with allowed cyclic separations from d to 2d−1. In particular A₁ is a single edge, A₂ is a five-cycle, and A₃ is the eight-site Andrásfai graph. Each level below is independently certified using its maximal positive domains and its minimal excluded domains.

| Target | Supports mapping to the target | Maximal positive supports | Minimal excluded supports |
|---|---:|---:|---|
| A₁ | 28,037 | 133 | 158 of size 5, all induced five-cycles |
| A₂ | 55,865 | 175 | 334 of size 8, in four isomorphism types |
| A₃ | 62,912 | 106 | 92 of size 9 and 30 of size 11 |
| A₄ or any A_d | 63,068 | 45 | 92 of size 9, in the two stated types |
| Ordinary three-colouring | 65,323 | Calculated using the A₄ cover plus 13 additional actual three-colourings | 22 of size 11, all induced Grötzsch graphs |

The witness for each maximal positive support is a literal vertex-by-vertex map. For each minimal exclusion at the first three levels a separate constraint solver exhausts assignments into the prescribed target and verifies infeasibility. Taking all subsets of the positive supports and all supersets of the exclusions yields a disjoint partition of all 65,536 masks at each level.

## Why these finite tests decide all circular values

A graph with at least one edge has circular chromatic number at most r if its vertices can be placed on a circle of circumference r with every adjacent pair separated by at least one in both directions. At r=p/q rational, multiplying positions by q and rounding each down gives an edge-preserving map to the circular clique on p labels with minimum gap q. A feasible smaller circle may be expanded first, so feasibility is monotone in r.

On n vertices the optimum circular value is rational with numerator at most n. Fix a cyclic order, cut the circle, and use nondecreasing positions x₁,…,xₙ. For an edge i<j impose xⱼ≥xᵢ+1 and xᵢ≥xⱼ+1−r. Add the order inequalities of increment zero and x₁≥xₙ−r. These are difference constraints. They are feasible precisely if every directed cycle has total increment at most zero: the forward implication follows by summation; in its converse the longest paths from a zero-weight added source give feasible finite potentials, since nonpositive cycles can be removed. A simple cycle therefore gives an inequality br≥a with a the number of edge-increment arcs and 0≤a≤n. A cycle using no circumference arc cannot have a positive total increment. The smallest circumference for this order is the largest of its simple-cycle ratios, attained, and the minimum over the finitely many orders retains the numerator bound. Graphs with an edge automatically need circumference at least two.

Every nonbipartite support in the census contains an induced five-cycle, which requires at least 5/2: a random unit arc has expected 5/r vertices and contains at most two. Any A₃-positive support missing A₂ contains one of the eight-site exclusions. Its circular value exceeds 5/2 and is at most 8/3; no rational with numerator at most eight lies strictly between those endpoints. In the same way, each A₄-positive support outside the A₃ family contains an eleven-site A₃ exclusion, since all nine-site exclusions already forbid A₄. No rational with numerator at most eleven lies strictly between 8/3 and 11/4. These facts give the first three nonintegral rows of the spectrum.

For integer k≥3, any feasible circular value strictly below k gives a proper k-colouring whose edges oriented from colour c to c+1 modulo k contain no directed cycle. To see this, choose d large enough that k−1/d is still feasible and use the circular clique on kd−1 residues with gap d. Divide each label by d for its colour and remainder. Along an oriented edge the remainder is nondecreasing, and it strictly increases on a wrap from k−1 to zero. A directed cycle would include a wrap. Conversely, from such an acyclic orientation take a topological ranking of all n vertices and choose d=n+1. Sending v to d·c(v)+rank(v) modulo kd−1 preserves edges: forward edges across a one-colour gap gain a positive rank difference, including the wrap, while a gap of two through k−2 colours permits either rank order. Thus an acyclic cyclic orientation exactly detects a circular value strictly below k.

For k=3 the checker exhausts the proper colourings of each of the 92 physical obstructions with the first vertex fixed to colour zero. They have 1,880 such colourings in total, and every one contains a directed cycle. A separate induced-isomorphism check examines all 11,440 nine-subsets of the original graph, finding exactly the 92 copies in the theorem. For k=4 every one of the 22 minimal non-three-colourable supports is isomorphic to the Mycielskian of the five-cycle. The source constructs that model's eleven rows directly, verifies all 22 induced isomorphisms, and exhausts all 3,120 of its proper four-colourings with the first colour fixed. Each contains the required directed cycle. A literal four-colouring of the full sixteen-site graph gives the matching upper bound. This yields exactly the last two spectrum rows and excludes every other rational or irrational value.

## Positive outside-mass estimates

These circular domains also give readily evaluated neighbourhoods in the full original weight simplex. If a normalized weighting has total arbitrary outside mass at most the bound below, its minimum unordered half energy is at most 1/50, with equality precisely on a complete balanced physical five-cycle blow-up. The minimum-degree condition is unnecessary.

| Registered domain containing the inside support | Number of covered faces | Admitted outside mass |
|---|---:|---:|
| Some A₂ maximum | 55,865 | 27/6,400,000 |
| Some A₃ maximum | 62,912 | 27/89,600,000 |
| Some A₄ maximum or A₃ maximum | 63,068 | 9/358,400,000 |

Every chosen A₂ map has at most four sites per fibre. The original A₃ maps for all 106 maxima have at most four after any one-colour deletion and fold, as do the A₄ maps after any two folds. Use the five-cycle base R₂=3σ²/40 with σ=3/(100·4). The authenticated stronger eight-site F₃ theorem gives inside cost at most (2−δ)²/200 when every colour has mass at least δ. Its linear deficit factor (4−1/8)/200 times R₂−R₃ exceeds R₃/4 for R₃=R₂/14. The A₄ bound gives the next step with R₄=R₃/12. The same inside-half extension, deletion of a light colour and thick-core equality argument prove every stated endpoint. The four eleven-site masks that require A₄ have folded fibre size at most three and therefore permit **1/22,400,000** outside mass. Of the eleven-site deletions, 22526 minus 12 or 14 and 24542 minus 8 or 12 actually map to A₃. [Physical collar proof](https://github.com/tharunekam/math-work/commit/9bc6dd012fc4aa28e73f092786fe63488d274bf4) · [Source of the genuine F₃ margin](https://github.com/tharunekam/math-work/blob/c4ab6fac075b0885dd570397eb5a604dc8658514/research/math-fleet/workers/w113/release/all-weightings/Vega13-equality.md)

There is a larger weak bound on the 28,037 bipartite domains. If they carry at least 4/5 of the full mass, their heavier side carries at least 2/5. Razborov's independent-set bound gives a half of cost at most 1/50, strictly below it when the outside mass is less than 1/5. A balanced five-cycle with one class outside realizes equality at the stated endpoint.

Run `python verify_original_circular_domains.py` and `python verify_original_circular_spectrum.py` in the worker directory. The two JSON receipts bind original source digests, every maximal map, all minimal obstructions and the exact counts. The statements classify the maps available on the original physical support. A different source graph may also have its own map into a smaller circular target.
