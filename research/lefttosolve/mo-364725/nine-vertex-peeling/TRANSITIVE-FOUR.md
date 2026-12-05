# Nine-point dimension four with 27 top faces or transitive top support

Let X be an integral-acyclic four-dimensional complex on nine vertices and f its number of five-vertex top faces. The rank-or-corank-nine criterion in W01's NINE-ELEMENT-UNIT-BASES.md and the physical h ≤ 11 analysis in FOUR-DIMENSIONAL-SPARSE.md allow the following extensions.

For f=27 the nine raw off-top counts sum to 4f=108. Unless they are all 12, one chart already has at most 11 off-top faces. If they are all 12 and a tetrahedral ridge belongs to only one top face, choose an apex outside that five-set. The free ridge survives in the deletion/link chart and eliminates its corresponding off-top column. Otherwise all T occupied ridges have valence at least two. The binary sum of the 27 top boundaries is a nonzero three-cycle, since the top columns are independent modulo 2. Its support has size at least five: each of the four triangular subfaces of a tetrahedron in a binary cycle needs a different other tetrahedron. There are therefore at least five odd ridges of valence at least three. Thus 2T+5≤135 and T≤65. Some apex has at least ceil(4T/9) occupied ridges through it. Its active relative rank is at most floor(5T/9)−27≤9 by ACTIVE-ROW-RANK.md, so it extends. No purity assumption on X was used.

If the top family admits a transitive group, all other unsettled f can also be excluded. VERTEX-TRANSITIVE.md in the neighboring nine-vertex-cyclic folder proves that every transitive group on nine points contains a regular C9 or C3×C3. For either translation action a five-set has trivial stabilizer because a nonidentity stabilizer would have order divisible by 3 and partition its elements in orbits of length divisible by 3. There are fourteen orbits of length nine. The general sparse range f≤27 above and the general dense range f≥48 leave only f=36 and f=45.

The program transitive_four.py enumerates every four- or five-orbit choice. First it tests binary independence of the top boundaries. For every surviving top family F it closes F under faces to K, computes the rank of the boundary of its occupied tetrahedra over F₂, and compares it with |K₃|−|F|. If this equality fails then H₃(K;F₂) is nonzero. Such a top closure cannot occur in X because any three-cycle supported in K must bound using the same top faces as X. These two exclusion tests exhaust the four cases.

| Action | f | Top dependence | Nonzero closure H₃ |
| --- | ---: | ---: | ---: |
| C9 | 36 | 69 | 932 |
| C9 | 45 | 265 | 1737 |
| C3×C3 | 36 | 282 | 719 |
| C3×C3 | 45 | 988 | 1014 |

Each row sums to the full binomial orbit-choice count of 1001 or 2002. Consequently every nine-vertex four-dimensional original whose top faces are transitively permuted on vertices admits the same-vertex integral-acyclic extension. The remaining asymmetric middle range is open.