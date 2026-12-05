# Sparse halves on every support admitting a homomorphism to the five-cycle

In the original 13-vertex Vega graph, exactly 7,638 of the 8,192 vertex subsets admit an edge-preserving map into $C_5$, including the empty set. There are 56 inclusion-maximal such supports, comprising six of size nine, 44 of size ten and six of size eleven. Restricting their explicitly recorded maps supplies a homomorphism for every covered subset. All subsets on at most seven vertices are covered. The remaining 554 contain at least one of 80 inclusion-minimal obstructions, all on eight vertices. They have four isomorphism types with multiplicities 13, 42, 21 and 4.

| Support size | Admits a map | Contains an obstruction |
| ---: | ---: | ---: |
| 0–7 | 5,812 | 0 |
| 8 | 1,207 | 80 |
| 9 | 511 | 204 |
| 10 | 102 | 184 |
| 11 | 6 | 72 |
| 12 | 0 | 13 |
| 13 | 0 | 1 |

Let $w$ be a nonnegative original unit weighting supported on any of these 56 maximal sets. Sum the weights in the classes of any recorded map to get $a_0,\ldots,a_4$. Any quotient half $y$ lifts by scaling the mass in class $i$ by $y_i/a_i$ when $a_i>0$ and by zero when $a_i=0$. Its mass and coordinate bounds hold on the original graph. Each original edge joins consecutive classes, so nonnegativity bounds its original unordered energy by the quotient energy. Thus
$$
m(w)\le \min_i \left(\max(0,\tfrac12-a_i-a_{i+2})\,\min(a_i,a_{i+2})\right)
\le \tfrac1{50}-\tfrac1{80}\sum_i |a_i-\tfrac15| .
$$
This uses the exact weighted five-cycle formula and sharp distance bound in the adjacent directory. It covers the entire real weight simplex of each listed maximal support, including boundary points.

Suppose $m(w)=1/50$. The five class masses must then be exactly $1/5$. For two consecutive classes $i,j$, take all the mass in $i$, half the mass in $j$, and all the mass in the unique class nonadjacent to both. The original cost is exactly half the weighted edge sum between $i$ and $j$. If $D_{ij}$ is the sum of $w_vw_q$ over the missing pairs in these classes, this gives
$$
m(w)\le 1/50-\tfrac12\max_{i\sim j}D_{ij}.
$$
Consequently every pair of positive-weight vertices in successive classes must be adjacent. The homomorphism already rules out edges within each class and across nonconsecutive classes. On this support the original graph is therefore a complete blow-up of the five-cycle with balanced class totals. Conversely, summing over a complete blow-up preserves every energy, and the balanced quotient has minimum $1/50$.

It follows that among the 7,637 nonempty covered supports, precisely the 324 previously enumerated induced five-cycle blow-ups can attain equality with positive mass at every listed vertex. Their sharp weightings are exactly the 42 balanced products, including intersections and boundaries, in the earlier original-graph enumeration. The other 7,313 nonempty covered supports give strict inequality at every weighting of exactly that support. The 554 supports containing an eight-vertex obstruction lie outside this support-classification argument.

The independent verifier checks all original edges under 56 maps. On each of four obstruction representatives it fixes the first color to zero by a rotation, then exhausts all $5^7$ labelings, 312,500 normalized assignments in total. Explicit vertex permutations identify each of the 80 original obstruction masks with one representative. For every one of the 8,192 original masks the verifier checks exactly one alternative: containment in a certified positive support or containment of an obstruction. It also verifies maximality and minimality. A deliberate corruption giving one obstruction the empty adjacency relation was detected.

Run `node verify_cyclic_homomorphisms.mjs C00PrimitiveGuard.lean cyclic-homomorphisms.json`. The immutable original graph source digest is stored in the certificate.

