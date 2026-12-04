# Independent geometric exclusion for the six saturated three-component supports

The ordinary fixed-apex setting is that of TWO-EDGE-COMPONENTS.md, with three surviving ordinary components. Consider a single connected satisfied signing whose three even coordinate columns occur, and in which there is no pure column of magnitude one or three. Then D has a full-row unit minor, allowing a change of ordinary spanning trees.

## Review of the support sieve

After the ordinary graph is formed, each two-occurrence triangle has both variables in one component. An even nonzero column must therefore be one of the three even axes. A surviving three-occurrence triangle is monochromatic, a singleton/double, or a rainbow. Under the stated pure-column exclusions, the remaining types are exactly the twelve oriented gains up to overall sign and the four normalized rainbows. Zero columns impose no support choice.

The parallel classification script classify_even_anchors.py tests all 65,536 supports. No determinant using even columns is a unit, so testing triples among the sixteen extras suffices. The even axes generate 2Z³, so full binary span is equivalent to integral column surjectivity. The 24 signed coordinate permutations modulo overall sign preserve every sieve condition. The tetra-relations.json generation in scan.py enumerates seven possible values on each of six directed edges and takes true alternating oriented face sums. The full face support of each tetrahedron is retained even when a type cancels in its signed type-coordinate relation. When the three base axes are projected away from the relation coordinates, the projection is injective on the rational kernel since those three columns are linearly independent. Testing rank against the number of extras therefore tests full rational kernel rank. Full rank and unit Smith factors for the relation columns are necessary for their lattice to equal the integral kernel, a primitive sublattice of the free type coordinates. These checks leave the six signed-coordinate orbits in the table. The independent geometric test below starts again from explicit physical colorings. It does not import that relation cache or classification code.

| Mask | Necessary lock if D lacks a unit minor | Geometric relation rank | Required rank |
| --- | --- | ---: | ---: |
| 111 | 2→3 and 3→2 | 4 | 6 |
| 399 | 2→3 and 3→2 | 5 | 6 |
| 591 | 2→3 and 3→2 | 4 | 6 |
| 623 | 2→3 and 3→2 | 5 | 7 |
| 1647 | 2→3 and 3→2 | 6 | 8 |
| 26643 | 1→2, 2→3 and 3→1 | 3 | 6 |

Here a lock refers to the repeated physical nodes of *each* triangle of that indicated singleton→double type lying in one balanced cluster.

## Why each lock is necessary

For each of the four rainbow supports, there are G triangles with singleton 2, double 3, H triangles with singleton 3, double 2, and at least one R triangle with one physical edge in all three components. Any physical G whose double can cancel supplies ±e2. An arbitrary old H still has coefficient ±1 in row 3 and zero in row 1, and an arbitrary old R still has coefficient ±1 in row 1. Those three columns have determinant ±1 by expansion in rows 1 and 3. Similarly a canceled H gives a unit determinant with an old G and an old R. Thus a counterexample forces the repeated physical nodes of every G and H to stay aligned throughout all connected satisfied signings. The signed sweep puts each such repeated pair in a single balanced cluster. For the first mask this also directly excludes the nine-type algebraic witness: the cache has only one relation with unequal G+ and G− coefficients, namely G+−G−=2(2e3), so an actual tetrahedron with that relation is forced. The two repeated groups and two cross-pair ordinary edges of magnitude 2 are exactly the balanced-block contradiction of TWO-EDGE-COMPONENTS.md.

In mask 399, all nonzero odd columns are arrows 1→3, 2→3, and 3→2. Since a mixed triangle always has odd singleton entry and the starting chart has no pure units, this is its complete physical digraph. If either cyclic arc becomes a pure unit at its singleton, all three vertices reach this root via the physical arrows. Choose one outgoing edge per nonroot toward the root and the pure root column. Sorting by distance gives a triangular unit matrix even if the chosen nonroot doubles change on these signings. Thus every cyclic double is universally aligned and locked. The same reasoning locks every double in mask 26643, a strongly connected directed three-cycle. These two exclusions can instead be read off directly from INCOMING-CYCLE-EXCHANGES.md: mask 399 has no external arrow entering component 2 of its unique cyclic sink and mask 26643 has no external source.

## Independent local check

The program six_orbits_geometric_check.py defines the six supports explicitly and tests all 117,649 assignments of zero or one of six signed component labels to the physical edges of a tetrahedron. It derives the four oriented faces directly from its ordered vertices. It rejects faces with one occurrence or with two occurrences in distinct ordinary components and checks that every nonzero face type actually belongs to the support under test. For every physical mixed triangle in the required locking list it identifies its two distinct repeated physical nodes in its *forced group partition*. It does not contract any edges of the underlying ordinary graph. An ordinary edge whose endpoints lie in the same group cannot evaluate nonzero. Two ordinary edges joining the same two distinct groups cannot do so either, by the original balanced-block path proof. Every candidate here has no pure unit, so a mixed triangle in the retained colorings always has aligned double contributions.

After these necessary physical-node tests the checker merges equal normalized projected four-face relations and computes their rational rank directly. Every one is strictly below the integral-kernel requirement. These are upper bounds on what any actual tetrahedra can generate. The exact supported sets and normalized relations are in six_orbits_geometric_check.json. The checked conclusion concerns the all-even-axis, no-pure-one, no-pure-three chart and by itself does not resolve the unrestricted three-component case.
