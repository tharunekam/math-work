# Completing the order-20 action on 20+20+20+5+1 directions

Let G=C10 × C2 act regularly on each of three twenty-point sets A,B,C, by its quotient C5 on a five-point set D, and trivially on the remaining point ∞. A complete 2-(66,6,1) design with this action has just two possible arrangements of the blocks through ∞. **In the arrangement where D is split across those blocks, the fourth published design of Banakh–Hetman–Ravsky is the unique design up to isomorphism.** This uniqueness allows all six ordinary block orbits to change simultaneously. The alternative where D∪{∞} is a block reduces to a further five-row search.

The [complete uniqueness theorem](UNIQUENESS.md) eliminates the second arrangement and shows that the prescribed action follows from a single fixed point of C5.

## The forced short orbits

Removing ∞ from its thirteen incident blocks gives a G-invariant partition of the other 65 directions into five-sets. Write K for the unique subgroup of order four and L for the unique subgroup of order five. A part consisting only of regular-orbit points has stabilizer of order dividing five. Its orbit must fit among thirteen parts, so its stabilizer has order five, and the part is an L-coset in one regular orbit.

A part meeting D and also a regular orbit is not stabilized by an element of order five: that would force the whole D-cycle into the part. Its orbit contains at most five parts, since different parts have disjoint nonempty D-intersections. Thus its stabilizer has order at least four and divides four. It equals K. Such a part contains one point of D and one regular K-coset. Its five translates use all of D and an entire regular orbit. This gives exactly two possibilities.

* **D split.** After relabeling, A splits into its five K-cosets paired respectively with the five points of D; B and C each split into four L-cosets.
* **D together.** D itself is a part; each regular orbit splits into its four L-cosets.

In the split case consider a pair from D. Its block is stabilized by K, which fixes both points. It cannot contain ∞, and it cannot consist of six points of D. It consists of a regular K-coset and two D-points. It cannot meet A, as then two points of its K-coset already lie together on an ∞-block. Each of the two cyclic difference classes of D-pairs therefore goes with one of B and C. They cannot go with the same regular orbit, since either orbit of blocks uses all pairs internal to the K-cosets in that regular orbit. Interchanging B and C and translating regular orbits independently brings these two short orbits to the displayed catalogue representatives.

The resulting five short orbits cover all pairs (x,x+h) inside every regular orbit for each of the three involutions h of G. Any additional block stabilized by an involution and containing a regular point would repeat one such pair. A block stabilized by L outside ∞ cannot have size six, since L acts freely on each of the other four point orbits. Thus all remaining blocks form six full orbits of length twenty.

## Exact completion with all six full orbits free

The five short orbits are used only to remove their covered point-pair orbits. The remaining counts within A,B,C are 8,6,6. Between each two regular orbits the count is 20. Between D and A,B,C the counts are 4,3,3. A representative row records its numbers of points in A,B,C,D. Across the six rows these sum to 12,11,11,2. Their pair products, or the internal binomial coefficients, have to realize each stated pair-orbit count. Exhausting this small integer system gives exactly three sorted matrices.

In each regular orbit enumerate the row subsets up to translation, retaining just the baskets of six subsets whose internal differences jointly cover that orbit's prescribed pairs once. All three matrices have 144,72,72 ordered baskets for A,B,C. Each row meets A, so independent translation of each block representative realizes the chosen A-subsets. For two columns, exhaust the possible relative row shifts that place all twenty cross differences once. Subtract one common shift to normalize the shift of the largest rectangle to zero. Independently normalizing B and C this way is valid: their absolute translations modulo five are restored when fitting D. Translations by elements trivial on D preserve every short orbit. For each candidate for the first three columns, try the 25 placements of its two D-entries and all possible residual B,C translations modulo five.

| Matrix | A,B placements | A,B,C trials | Three regular columns fitted | Full designs | Explicitly isomorphic to BHR |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 2,016 | 41,760 | 0 | 0 | 0 |
| 1 | 3,000 | 41,760 | 0 | 0 | 0 |
| 2 | 3,000 | 65,088 | 48 | 24 | 24 |

The final 24 labelled representatives all give 143 blocks and cover all 2,145 point pairs. The accompanying point permutations certify their isomorphisms on the entire block lists. Reproduce with `node verify.mjs` and compare with `receipt.jsonl`.

## The remaining fixed-point arrangement

If D itself is a part, all D-pairs have already been used. An additional block outside ∞ has at most one D-point. A block stabilized by an involution h has three h-pairs of regular points and no D-point. It cannot have two h-pairs in the same regular orbit: its ten translates would repeat some pair in that h-difference class. For each h, exactly one short block orbit covers its three regular h-difference classes. Each such block contains one h-pair from each regular orbit. No subgroup of order four can stabilize a six-subset of regular points. Hence the remaining blocks have three orbits of length ten, one per involution, followed by five full orbits of length twenty.

In the five full rows the remaining within-orbit counts are 6,6,6, each regular cross count is 14, and each cross count with D is 5. The column sums are 9,9,9,3. Up to interchanging B,C and reordering rows, the unique numerical profile is

    A B C D
    0 2 3 1
    2 2 2 0
    2 2 2 0
    2 3 0 1
    3 0 2 1

The classification of the split arrangement alone excludes it from occurring as a root-direction design in the requested 133-point geometry: the adjoining four-design census already excludes BHR itself. The [Klein-four parity argument](UNIQUENESS.md) eliminates the together arrangement.
