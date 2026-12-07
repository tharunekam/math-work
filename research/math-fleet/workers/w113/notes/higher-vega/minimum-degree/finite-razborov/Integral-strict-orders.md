# Integral Grötzsch profiles at seven strict-one-third orders

Every triangle-free, non-three-colorable graph of order $n\in\{50,53,56,59,62,65,68\}$ and minimum degree strictly greater than $n/3$ has a set of `floor(n/2)` vertices spanning at most `floor(19 n² / 1000)` unordered edges. Combined with the closed `16/47` result in `verified-jin-sixteen.mjs`, the sparse-half inequality `50 e(S) ≤ n²` follows on this branch for every order through 70. The reduction still uses the strict degree assumption. The finite computation uses only the eleven marked-vertex incidences and the physical degree bound.

| Vertices | Minimum degree used | Integer defect | Labeled allocations | Dihedral orbits | Feasible labeled histograms | Edges allowed |
|---:|---:|---:|---:|---:|---:|---:|
| 50 | 17 | 7 | 37,170 | 3,822 | 17,670 | 47 |
| 53 | 18 | 8 | 123,856 | 12,664 | 54,846 | 53 |
| 56 | 19 | 9 | 393,721 | 39,798 | 160,285 | 59 |
| 59 | 20 | 10 | 1,205,007 | 121,525 | 459,776 | 66 |
| 62 | 21 | 11 | 3,558,151 | 357,393 | 1,258,950 | 73 |
| 65 | 22 | 12 | 10,183,892 | 1,021,883 | 3,381,357 | 80 |
| 68 | 23 | 13 | 28,315,716 | 2,836,956 | 8,808,115 | 87 |

## Chromatic case split

Bedenknecht, Mota, Reiher and Schacht prove in Corollary 1.3(b) that every triangle-free graph with chromatic number at most three and minimum degree strictly above $n/3$ contains a floor-half spanning at most $n^2/50$ edges. They derive this from their Theorem 1.2 and Chen–Jin–Koh's homomorphism theorem. Combining their published result with the marked-graph branch gives two unrestricted-chromatic corollaries. Every triangle-free graph with $n\leq70$ and $\delta>n/3$ has a sparse floor-half. At arbitrary order the same conclusion holds whenever $47\delta\geq16n$. The computed improvement to $19n^2/1000$ at the seven listed orders and the arbitrary-order $1999n^2/100000$ certificate apply to the non-three-colorable branch. [Original paper, pp. 1–3](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

## Accounting for all physical class sizes

Complete the given graph to a maximal triangle-free graph on the same vertices. Adding edges during completion preserves its minimum-degree lower bound and non-three-colorability. The canonical reduction's Proposition 3.7 and Lemma 3.1 supply the eleven marks of the Grötzsch graph. Their exact invocation on a finite input is exhibited in `GrotzschPhysical.lean`, theorem `closed_jin_noncolorable`.

For each vertex record the bit mask of its neighbors among the marks. An edge can only join disjoint masks. The eleven mark weights are `(3,3,3,3,3,2,2,2,2,2,4)`. Every legal mask is an independent set in the marked graph, and its score is at most ten. The eleven score-ten masks are the eleven rows of the original marked adjacency matrix $A$. Write $m_i$ for their multiplicities. For each of the other 92 masks $r$, let $b_r$ be its multiplicity and let $D_r=10-w(r)>0$.

Put $d=\lfloor n/3\rfloor+1$, and write $h_j=\deg(j)-d$ for the degree surplus of the marked vertex $j$. Summing the mark degrees by weight gives the exact integer equation

$$
\sum_j w_j h_j+\sum_r D_r b_r=10n-29d.
$$

The Lean source `GrotzschIntegralBudget.lean` expresses this equation on the actual graph, grouping the physical vertices by all Boolean incidence profiles. Its native replay remains pending. All variables in this equation are nonnegative integers. Once they are fixed, the eleven tight multiplicities are forced. Write $v_j=d+h_j-\sum_{r\ni j}b_r$. The exact matrix $C=10A^{-1}$ from `verified-jin.json` gives $m=Cv/10$. The verifier independently multiplies the two integral matrices and checks $AC=10I$. Negative or nonintegral multiplicities cannot occur. For a physical vertex of nonempty deficient type $r$, its possible neighbors are among the classes with masks disjoint from $r$. An empty-mask vertex must additionally be excluded from its own count. We discard a histogram only when this upper bound is below $d$. The remaining histograms may include upper-bound models that no actual graph realizes.

## Physical witnesses and coverage

Each of the ten registered half patterns on the regular Grötzsch blow-up orders all legal masks by their incident mass to the pattern. Fill these classes in order until exactly `floor(n/2)` vertices are taken. If all ten initial orders miss the sharper nineteen-per-thousand cap, repeat them using a weighted sum of their initial and selected incident masses. Both sorts use reproducible integer tie breaks. The actual edge count in the selected vertices is at most the sum of products of selected sizes for distinct disjoint types, plus the binomial coefficient for the zero type. This directly bounds an induced subgraph of the original graph. Every covered histogram has an explicit ordered selection. Large permutations of indistinguishable vertices never enter the proof.

Rotations and reflections of the marked pentagon act on every atom, simultaneously permuting its shadows and fixing its apex. The enumerator orders the coordinate blocks by group orbit. For each block it takes one lexicographically maximal multiplicity vector under the stabilizer of its preceding blocks. At a leaf the orbit size is ten divided by the final stabilizer order. Orbit sizes and the labeled counts have a second check. The unrestricted coefficient of $z^{10n-29d}$ in the product of the geometric series for all 103 atoms gives the labeled count. Applying the same coefficient calculation to the cycles of each group element gives the orbit count by Burnside's lemma. Across the seven orders these checks account for 43,817,513 labeled allocations, 4,394,041 orbits and 14,140,999 surviving labeled histograms.

At order 50 a separate complete verifier enumerates all 37,170 labeled allocations without symmetry. It rebuilds every mark incidence on fifty individual physical vertices and tests witnesses by counting distinct unordered pairs of those vertices. All 17,670 surviving arrays pass the 47-edge cap.

Run `node verify-integral-orders.mjs` from this directory. It checks every recorded allocation count, witness-order count and upper bound against `verified-integral-orders.json`. These files give a finite exact arithmetic proof. The seven enumerations were executed in JavaScript.
