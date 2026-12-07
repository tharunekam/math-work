# Linear order is necessary in each degree-free stability conclusion

Let ε=1/50−β denote the gap in the unordered sparse-half minimum. Within the class of finite weighted graphs mapping into an Andrásfai graph, no function o(ε) can uniformly replace the vertex deletion, weighted edge edit, or class-mass errors in the linear stability theorem at bae7f290209d6a9baaaf70d9e04e66eadecd8708. Three explicit examples give exact minimum energies for every 0≤t≤1/20.

| Example | Exact β | Metric forced for t>0 |
| --- | --- | --- |
| F₃ near one of its pentagons | 1/50−3t/25+17t²/25 | Deleting mass exactly t is necessary and sufficient to map to C₅ |
| Balanced pentagon with one missing small edge | 1/50−t² | Symmetric-difference distance exactly t² from every closest complete pentagon blowup |
| Pentagon with adjacent weights shifted by t | 1/50−t/5 | Every five-part partition has maximum class-mass error at least t |

Consequently a linear absolute vertex-deletion coefficient must be at least 25/3 in the limit. A coefficient for weighted symmetric difference must be at least 1 and a coefficient for final class-mass error must be at least 5. The examples address the order of dependence and these lower bounds. The upper constants in the companion theorem are 700, 1140 and 1420, respectively.

## Deleting vertices

Write F₃ as the eight-cycle on 0,…,7 together with the four opposite chords. This is obtained from the difference-set definition by following the cyclic step 3. Its vertices 0,1,2,3,4 induce a pentagon. Give each of those five mass (1−3t)/5 and each of 5,6,7 mass t.

The full eight-site support has no C₅ homomorphism. The differences along its eight consecutive rim edges would be signs ±1 modulo five. Every four-edge subpath has endpoints adjacent by an opposite chord, so its sum must be congruent to ±1. A sum of four signs has even value in [−4,4], leaving only ±4. Thus all eight signs agree, which cannot close the rim modulo five. Every retained site has mass at least t. Deleting any one light site suffices by the single-site contraction F₃−v→F₂. Hence the exact deletion cost is t.

The half filling sites 0,3,5,6 and partially filling site 1 has energy 1/50−3t/25+17t²/25. The finite symbolic replay below proves it minimizes throughout the stated range.

## Editing edges

Split each of two consecutive classes of a balanced C₅ into two vertices, of masses 1/5−t and t. Keep all prescribed cycle edges except the edge between the two small vertices. All seven open-neighborhood sets in the resulting graph are distinct. Every complete blowup of C₅ has at most five different open-neighborhood sets, so some positive pair must be edited under every partition. Each pair weighs at least t². Adding the single missing edge attains this cost.

The underlying balanced blowup has β=1/50, and losing the edge saves at most t² in any half. Number the vertices by classes (0,0,1,1,2,3,4), with smaller vertices numbered 1 and 3. Fill vertices 1,2,3,5, and partially fill vertex 0 to total mass 1/2. This half occupies both small endpoints fully while its energy in the complete host is 1/50. It attains the stated new minimum.

## Perturbing class masses

Give the five vertices of C₅ respective masses (1/5+t,1/5−t,1/5,1/5,1/5). A partition into five nonempty classes must put a single vertex into each, so its largest mass discrepancy is t. A partition with an empty class has discrepancy at least 1/5. Filling vertices 0 and 3 and partially filling vertex 2 gives energy 1/50−t/5; the replay establishes optimality.

## Exact interval replay

For fixed t a minimizing half may be chosen with at most one partially occupied vertex. Indeed, if two coordinates are interior, moving equal and opposite mass between them gives a concave quadratic (or an affine function if the sites are nonadjacent). At least one endpoint saves or preserves energy and removes an interior coordinate. Iterate.

For each partial index and subset of wholly occupied indices, the partial mass and its capacity are affine functions of t. Their constraints give a closed rational interval. On that interval the energy is a quadratic with rational coefficients. The verifier subtracts the displayed optimal value, checks both endpoints and any interior minimum, and requires an explicit endpoint policy to agree identically on the whole parameter interval. It checks 240 feasible indexed intervals for F₃, 144 for the missing edge, and 30 for the unequal pentagon. Degenerate intervals are included. The code and its integer/fraction replay are in `verify-andrasfai-stability-examples.py` and `andrasfai-stability-examples-replay.json`.
