# Residual pencil tests for exterior primitivity

Let P be a physical plane in a hypothetical (133,3,13) geometry. Its thirteen point translations generate a transitive permutation group on the 120 exterior points U. If a point p of P has any of the six explicit direction designs below, these translations act **primitively** on U. This gives an obstruction from the six pencils of a single marked residual block. The known failure of the 13-section conditions in all six designs is independent. The proof gives necessary restrictions on the residual design in an arbitrary geometry.

Write D for the six directions of P at p in its 2-(66,6,1) direction design. For each d in D, the twelve other blocks through d, with d removed, partition its 60 exterior directions into twelve five-sets. Call these the pencil of color d. We use the [established physical quotient bounds](no-eight-point-exterior-block.md). A nontrivial exterior block system has size b in {2,3,4,6}. At each quotient vertex the thirteen generator images are different. Each physical line of P gives quotient orbits of sizes five and ten on the system. A physical ten-point pencil part covers such an orbit uniformly. On a ten-orbit the three generators have no fixed vertices. On a five-orbit their fixed-vertex profiles are (1,1,1) or (1,1,3). In the ordinary (1,1,1) case their permutations are the three marked pentagon reflections described in the preceding note.

## When all generators have no fixed blocks

If any center fixes a block, the five-orbit for its line with any other center also has a vertex fixed by that other center. Thus either all thirteen generators have fixed vertices or all are free of them. Odd b precludes a fixed block because its stabilizing physical point translation has no fixed exterior points. For b=6 fixed vertices have already been excluded.

In the fixed-free case every local orbit has size ten. The exterior blocks pair under the translation at p, giving 60/b fibers of b exterior p-rays each. At each color d, the twelve five-sets must partition into 12/b groups of b five-sets. Each group consists of transversals of the same five fibers and covers them. Indeed the corresponding ten-orbit contains five quotient block pairs and has exactly b physical ten-point parts, each mapping bijectively to the orbit. Accordingly every common cell cut out by any number of these color partitions has size divisible by b.

There is also an integral constraint on arbitrary residual designs. Let X be the incidence matrix from the 60/b fibers to the 6(12/b) groups, so each fiber is on six groups, each group on five fibers. Let K count the incidence of fibers with the seventy residual blocks disjoint from D. Each direction lies on seven of these seventy blocks. Pairs in the same fiber all occur among them, and any two distinct fibers lose exactly b cross-pairs for each common group. Therefore

    K Kᵀ = b(12 I + b J − X Xᵀ).

In particular on the orthogonal complement of the all-one vector the largest eigenvalue of X Xᵀ is at most 12. Two different fibers agree on at most b coordinates. At b=6 this recovers the [signed Gram formula](six-point-direction-fibers.md).

## Two-point blocks

The permutation that flips the two points in each exterior block commutes with every center translation, since each translation permutes these blocks. At p this simultaneous flip induces an involution on the 60 exterior p-rays. It preserves every colored pencil: the physical ten-point parts of the line represented by d are exactly the orbits of that line's three center translations. The flip permutes these orbits and preserves the p-rays in them.

The induced permutation is nonidentity. Otherwise the simultaneous flip would equal the translation at p everywhere on U. It would then commute with the translation at a distinct q of P. On a ten-point physical part of the line pq the two translations are disjoint perfect matchings, with different images at every point. Two such commuting matchings generate free four-point orbits, impossible on ten points. Thus the six-colored pencil system admits a genuine color-preserving involution.

## Four-point blocks with fixed vertices

The quotient has thirty vertices. If there is a fixed vertex, every generator has at least two fixed vertices by parity. The thirteen fixed sets are disjoint. Every line has at least one five-orbit, and the number of five-orbits is even. Four or more five-orbits would give its three colors at least four fixed vertices each. Together with the other ten colors this would require at least 32 vertices. Every line consequently has exactly two five-orbits and two ten-orbits.

**Every generator fixes exactly two quotient vertices.** The possible positive totals for a center p are two, four or six. If the total is four, on every line through p exactly one five-orbit contains three of the fixed vertices. Each other center q on that line fixes a vertex disjoint from those three. On that orbit it fixes exactly one, so among its two transpositions there is an edge within the three p-fixed vertices. All twelve q different from p would need different edges within p's four fixed vertices, which have only six pairs. If p fixes six vertices, each of the two five-orbits has three of them. This requires 24 distinct edges within the six vertices, which have fifteen pairs. Both alternatives fail.

At p its two fixed four-blocks give two exceptional fibers, each containing two p-rays. The other 28 blocks pair into fourteen fibers of four rays. At each of the six colors, the twelve five-sets must partition into two groups of size two and two of size four. A five-orbit has exactly one p-fixed vertex, two pairs of exchanged vertices and two physical ten-point parts covering it. This gives one exceptional fiber and two ordinary four-fibers on the ten directions of its two five-sets. Each ten-orbit gives five ordinary four-fibers on four five-sets. Thus each small group contains one of the exceptional fibers, and each large group is a union of ordinary fibers.

For the six-axis enumeration, start with one such partition. Its two small cells have size two modulo four. These cells contain the different exceptional fibers. At every new axis each of the small groups must cut out two points modulo four from precisely one of those two cells, and the two small groups must hit different exceptions. All other intersections must have size divisible by four. A large group's every intersection must be divisible by four. These conditions exactly characterize divisibility under successive common refinements, providing a necessary test without guessing the two fibers in advance.

## Unmarked quartet in the thirty-block quotient

There are exactly four globally unmarked quotient vertices. Connect two of them if a generator exchanges them, obtaining a simple graph. Its possible unlabelled graphs are a perfect matching, a three-leaf star and the complete graph.

Indeed, at an unmarked t every generator image carrying another color's fixed mark determines the unique physical line through the source color and the target's mark. The image and t are then in a five-orbit for that line. Its three fixed marks are distinct, and t is one of the two remaining vertices. The pentagon table gives exactly two arrows from t to the three marks on that line. Conversely every arrow to a marked vertex counts on exactly its corresponding physical line. The number of marked images is even and the thirteen images are distinct. Among the four unmarked vertices t has one or three neighbors. A simple graph on four vertices with all degrees one or three has precisely the three forms asserted.

## Six literal models

The three Zagreb examples, Banakh–Hetman–Ravsky, and the two W247 A4 and V4 direction designs are attributed and reproduced in the [previous six-design test](six-point-direction-fibers.md). The verified relabeling group gives 108 anchor orbit representatives covering all 858 actual anchors. For each representative the six axes are ordered as in the literal input. The figures below count partial tuples on the representatives; the absence of a full tuple is invariant under relabeling or changing axis order.

| Necessary condition | One axis | Two axes | Three axes | Four axes | Five axes |
|---|---:|---:|---:|---:|---:|
| Fixed-free pairs | 1,122,660 | 2,500 | 0 | 0 | 0 |
| Triples | 1,663,200 | 1,069,807 | 3 | 0 | 0 |
| Fixed-free fours | 623,700 | 7,411,026 | 0 | 0 | 0 |
| Sixes | 49,896 | 2,038,276 | 1,634,550 | 3 | 0 |
| Fours with fixed vertices | 5,613,300 | 3,184,307 | 0 | 0 | 0 |

The independent checker for the two-block involution condition enumerates every permutation of the sixty points preserving all six pencil colors. For any two distinct points, their relation is the unique shared colored five-set, or the seventh relation for no shared set. Backtracking assigns a point with the fewest remaining candidates, retains all bijections consistent with the assigned pairs, and counts all solutions. In 38,860 search nodes over the 108 anchors it finds exactly the identity at every anchor. On the cycle of length sixty with its undirected neighbor relation, the same search gives 120 automorphisms and the exact order-two counts of 31 with zero fixed points and 30 with two.

Each partition checker also tests an explicit positive synthetic fiber arrangement using its own six-axis search. The equal-six TSV is byte-identical to the independent two-half enumeration in the preceding note. The combining implication uses the four possible block sizes, the fixed-free versus fixed-vertex dichotomy, the abstract two-block involution, and the compulsory mixed partition for each center in the four-block case. Hence at any of the 858 marked schemes, no proper nontrivial block system is possible.

Generate the anchor input using the command in [six-point-direction-fibers](six-point-direction-fibers.md). From this directory the full native replay is

```sh
c++ -std=c++20 -O3 equal-fiber-pencil-partitions.cpp -o /tmp/w247-equal-fibers
for b in 2 3 4 6
do
  /tmp/w247-equal-fibers "$b" </tmp/w247-six-anchor-input.txt >"/tmp/w247-equal-$b.tsv"
  cmp "/tmp/w247-equal-$b.tsv" "equal-fiber-$b.tsv" || exit 1
done
c++ -std=c++20 -O3 mixed-four-pencil-partitions.cpp -o /tmp/w247-mixed-four
/tmp/w247-mixed-four </tmp/w247-six-anchor-input.txt >/tmp/w247-mixed-four.tsv
cmp /tmp/w247-mixed-four.tsv mixed-four-pencil-partitions.tsv
c++ -std=c++20 -O3 anchored-pencil-involutions.cpp -o /tmp/w247-pencil-involutions
/tmp/w247-pencil-involutions </tmp/w247-six-anchor-input.txt >/tmp/w247-pencil-involutions.tsv
cmp /tmp/w247-pencil-involutions.tsv anchored-pencil-involutions.tsv
```
