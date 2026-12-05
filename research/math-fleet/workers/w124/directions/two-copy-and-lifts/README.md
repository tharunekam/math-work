# MO460505(133) direction designs

These experiments concern the direction design at a point in a hypothetical
133-point space. They establish restrictions on possible constructions. They
do not settle the existence of the space.

## Catalog data

Vedran Krčadinac lists three Steiner 2-(66,6,1) designs admitting an
automorphism of order 13. The catalog makes no classification claim for
designs without that automorphism.

- Catalog: https://web.math.pmf.unizg.hr/~krcko/results/steiner.html
- Primary block lists: https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des
- W08 mirror: tharunekam/math-work at e7527f9a7b4f39be776c1dd2652918777c7aaa06,
  research/lefttosolve/mo-460505/ProjectionCertificates.lean
- W08's recorded original download SHA-256: b6650e1604d2efeb0680138a2fd7e041f4ac0b83ec577e2b1a4e7da0639cce16.
- Local normalized designs.txt: b2c8bcac6cef94ba54512f70d97df37ecea0f6b63429c5afec013616a24ddeb9.
- Local normalized designs.json: 37b1197d4363509b996084eac4f21ef1855b693e03cc7f723ef32942cd19b6ee.

All 429 primary-source block rows (2,574 entries) matched W08's block lists
in order. The two local formats label the points from 1 to 66. The two-copy
program checks every pair in every design and the common order-13 action.

## Switching two catalog designs

Given two designs A and C on the same point labels, form a bipartite graph
with a vertex for each block on each side. Connect the A-block and C-block
containing each pair. Choosing a whole connected component from side A or
side C preserves unique pair coverage. Conversely every design drawn from
these two block sets is obtained this way, with shared blocks treated as
identical. A component consists of a single shared block on each side or it
contains a genuine difference. The program contracts the vertices on side C
by joining all A-blocks touched by the pairs in each C-block. At least two
nontrivial components are required for a proper mix of A and C.

The six unordered pairs of catalog inputs suffice since interchanging sides
inverts the relative point permutation. Each input admits the same order-13
action (one fixed point and five 13-cycles). We test one support per orbit
and every fixed-point-free permutation of that support. At support sizes
2, 3, and 4 all support orbits have length 13.

For each of the six input pairs the census tests 1, 165, 7,040 and 498,960
relative permutations up to the stated symmetry for supports 0, 2, 3 and
4 respectively. For support up to three there is no proper mix. At size
four, distinct catalog inputs give no proper mixes. Each input paired with
itself yields 495 representatives with two nontrivial components. In every
case the program verifies that the permutation comprises two transpositions
on four points of one common block and that the two possible component
products equal the original design relabelled by either transposition.
The count agrees with 143 × binom(6,4) × 3 / 13 = 495. Thus no new
isomorphism class occurs within this search.

    g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic two_copy.cpp -o two-copy
    mkdir -p examples
    for support in 0 2 3 4; do ./two-copy "$support" all examples < designs.txt; done

## A cyclic group of order five on a prospective direction design

Form 13 groups of five points and one additional point infinity. The 13
groups together with infinity are blocks. To complete the pairs between
different groups, take the 13 translates of each of the quadratic residue
and nonresidue six-subsets of F13. These 26 quotient rows contain each pair
of groups five times. Give each incidence a label in F5 and develop the
26 labelled rows under addition of a common residue mod 5. The resulting
143 rows form a direction design exactly when the five differences for
each pair of groups are all distinct. Their sum must therefore vanish.

paley_lift.py imposes a simultaneous multiplier on the groups and scalar
on the labels, performs Gaussian elimination mod 5, and tests the remaining
nonvanishing linear forms up to overall scale. The JSON receipt identifies
each exhausted case, forced equality, or unfinished search. In particular a
budget-limited result carries no nonexistence claim.

    python3 -B paley_lift.py --nodes 500000

## Transverse projected STS of order 13

Suppose additionally that a projected external STS selects one point in
each group. Independent group label shifts put those 13 points at label
zero. The infinity-blocks all meet this set once. A developed six-block
has an allowed intersection size 0, 1, or 3. On each orbit of five developed
rows the five intersection sizes sum to 6, forcing either 3+3 or 3+1+1+1.
There are exactly 26 intersection triples, because the 78 pairs of the
13-set lie in unique 3-point intersections. Each of 26 orbits contributes
at least one triple. Thus every orbit has precisely one triple and three
distinct singletons.

In each quotient row, normalize its repeated label to 0. Its three singletons
give 78 variables overall. The 78 pair-sum equations hold over F5. The
designated triples partition the 78 pairs and form an STS(13). Conversely we
can test any proposed assignment of such triples by reducing the pair sums
and checking all remaining pair differences and singleton labels.

transversal.py tests all 20 × 20 translation-invariant choices for the two
starter triples. Exactly four cover pairs, each with rank 77. In all four,
two differences on group pair (0,1) are forced equal. The actual labels in
this test have no symmetry restriction. anchors.py additionally exact-covers
the 26 row columns and 78 unordered pair columns by orbits of options under
a specified multiplier. Its receipt reports precisely which symmetry was
imposed on the designated triples, with no symmetry imposed on labels.

    python3 -B transversal.py
    python3 -B anchors.py --solve

## Natural small Witt action on the 66 duads

No 5-transitive permutation group on 12 points can preserve a Steiner
2-(66,6,1) design on their unordered pairs. If such a design existed, the
unique block on duads {a,b} and {a,c} would be fixed by the pointwise
stabilizer of a,b,c. This stabilizer fixes the three internal duads, has
three orbits of length 9 on mixed duads, and is transitive on all 36 duads
of the remaining nine points by 5-transitivity. No union of these orbits
contains six duads. This rules out the full natural Mathieu M12 action
arising from the small Witt design. It leaves smaller automorphism groups
and other constructions open.

Reference for the 5-transitivity of M12:
https://hansc.win.tue.nl/mathieu.pdf

For the standard Paley quotient, the multiplier-3 exact cover gives 1,012
placements. One thousand have a forced repeated difference. The other twelve
have a four-dimensional kernel and no valid point up to projective scaling.
The rank histogram is 12 of rank 74, 52 of rank 75, 48 of rank 76 and 900
of rank 77. Negation admits no placements.

quotients.py considers all cyclic quotient-row multisets on the 13 groups.
Each 6-subset has orbit size 13, so a 26-row multiset consists of two such
orbits with possible repetition. Among 132 translation orbits of 6-subsets,
21 unordered starter pairs meet all group pairs five times. Multiplication
by nonzero scalars reduces these to four classes. For the four, respectively,
2, 8, 4 and 17 assignments of translation-invariant distinguished triples
meet each pair exactly once. In every assignment the unrestricted-label
sum equations force coincident differences. This enumeration covers all
cyclic quotient supports with cyclic placement of the transverse triples.

    python3 -B quotients.py

## PSL(2,11) on the duads of the projective line

Represent the 12 elements of the projective line over F11 as 0 through 10
and infinity, and label its 66 unordered pairs in lexicographic order, from
0 through 65. The action of determinant-one fractional linear transformations
has order 660. In a 143-block invariant design, the stabilizer of a block
has order at least 5. Since 660 = 4 × 3 × 5 × 11, every such stabilizer
contains a subgroup of order 3, 5, or 11. The program computes all subgroup
conjugacy classes of these orders directly. There is one class per prime.
Its representative fixes respectively 231, 13, or 0 six-subsets.

Every possible block orbit can thus be generated from a seed list of 244.
Of the resulting block orbits, only three meet the pair-packing condition,
with sizes 11, 11 and 55. Even their union contains at most 77 blocks.
Therefore no Steiner 2-(66,6,1) direction design is invariant under this
PSL(2,11) action. This also rules out its full projective linear overgroup
on the same 66 duads. The exact-cover verifier checks pair-orbit coverage
as well as the per-orbit packing condition.

    python3 -B duads.py
