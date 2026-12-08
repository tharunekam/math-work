# Short-diameter unit graphs and 70 full residue digits counted with multiplicity

Consider a prescribed distance r in at most eight planar sites of diameter strictly smaller than √3 r. The counts at sizes 2 through 8 are bounded above by 1, 3, 4, 6, 8, 10 and 12. These bounds and the diameter-gap inequality in DIAMETER-GAP-SECOND-MULTIPLICITY.md settle the n=70 full-support case. At full support the sites occupy all 25 residue digits.

## Small unit graphs

Scale to r=1. In the unit graph each vertex pair has at most two common neighbors by the circle intersection bound. An edge has at most one common neighbor, because the two equilateral completions are separated by √3. Two vertex-disjoint unit triangles cannot have three unit links between them. Such links must form a perfect matching, and every pair of matched sides lies in a unit quadrilateral. A four-cycle on distinct planar sites at unit distance is a parallelogram: the two common unit-circle intersections about opposite vertices are symmetric about their midpoint. Consequently the two triangles differ by a common unit translation. The six oriented sides of the first triangle have angles 60° apart. One is within 30° of the translation, so the cross-set diameter is at least √(2+√3).

Test the first potentially excessive edge counts 5,7,9,11,13 at orders 4,…,8, as well as every larger count. In a triangle-free candidate with m vertices and e edges, the sum of binom(degree,2) is bounded by 2[binom(m,2)−e]. The minimum occurs when the degrees differ by at most one. At equality each nonneighbor pair has exactly two common neighbors. For the exceptional degree pattern (4,4,3,3,3,3,3,3) at order eight, count two-edge walks starting at a degree-four vertex: at least 4·2=8 lead to a different vertex, but its three nonneighbors allow only six. Together with Mantel's elementary bound, these tests exclude all required triangle-free cases.

For the other graphs fix a unit triangle at vertices 0,1,2. Each outside vertex is adjacent to at most one vertex of this triangle. Enumerate these assignments, all choices of edges among the remaining vertices, and test the preceding combinatorial restrictions. Permutations of the anchor triangle and the remaining vertices separately remove duplicate graphs. For order seven just one graph remains, and order eight leaves eleven. For each one take complex coordinates in the basis 1,ω with ω²=ω−1, fix z0=0,z1=1 and normalize the first triangle's positive orientation by reflection. Each further unit triangle contributes one of its two signed equilateral equations. Each unit four-cycle contributes the parallelogram equation on opposite corners. Eliminate linearly over Q(ω).

The two orientation choices for the order-seven graph give inconsistent systems. At order eight there are 25 inconsistent systems, eleven with forced coincidence, prohibited diameter or wrong unit length, and four one-parameter systems. In each remaining case the parameter z has length one. Among the squared pair distances the six functions 2+2Re(ωʲz) for j=0,…,5 all occur. One of them is at least 2+√3, contradicting a squared diameter below three. The integer computations and the per-order receipt are in short-diameter-unit-graphs.mjs and short-diameter-unit-graphs.json.

## The large digits at 70

Run `node inner-diameter-cover.mjs --profiles 45 45 --g8`. Of 39 residual profiles ten have a digit of size m≥6. In each of these ten the largest digit has m=36,37 or 38. Let D,r be its two largest distances. The global count of D is at most m plus the known unit maxima over all other nonsingleton digits, which is at most 55. Thus D is the global diameter under unique rarity. If D≥√3 r, apply the m+12 bound to the large digit and the unrestricted unit maxima to the others. If D<√3 r, apply Vesztergombi's floor(3m/2) to the large digit and the new short-diameter unit bounds to the others. Either column gives a second rare length.

| Nonsingleton digit sizes | Maximum total r-mass at D≥√3 r | Maximum total r-mass at D<√3 r |
|---|---:|---:|
|2,5,6,36|65|69|
|3,4,6,36|65|69|
|3,5,5,36|65|69|
|4,4,5,36|65|68|
|4,6,38|64|69|
|4,8,36|67|70|
|5,5,38|64|69|
|5,6,37|65|69|
|5,7,36|67|70|
|6,6,36|66|70|

## The remaining digits

Ten of the 29 small profiles contain a five-site pentagon and a separate diameter edge, ruled out as in ORIENTED-RHOMBI-THROUGH-SIXTY-NINE.md. Of the other 19 profiles, eighteen force at least eight diameter rhombi by the same short-edge deficit. These require at least 33 abundant cross hues. Even the largest cross supply for the 19 profiles is 2,337, less than 33·71=2,343.

The last case has seven four-site rhombi, twelve equilateral short triangles and six singletons. At least two norm banks have at least nine true hues: if three banks had at most eight, their union on the rhombi would have components of order at most three, which allows only four rhombi. Let w_i=m_i−1 and write w_i=2+f_i, so f is 1 at seven digits, −2 at six, zero elsewhere. At each of the four banks the true edge supply is 75+6·45+Σ w_iw_j over its norm edges. Expanding the last sum and using the six-regular graph and Σf_i=−5 gives 585+Σ f_if_j. The two banks needing nine hues would require at least 2·9·71=1,278 edges. Their combined supply is at most 2·585+4·binom(6,2)+binom(7,2)=1,251: ignore negative products and allow all positive products into those two banks. This closes the last profile. The earlier range and this calculation prove the full-support stable-F25 statement at every cardinality 25 through 70. This is an ordinary finite argument.
